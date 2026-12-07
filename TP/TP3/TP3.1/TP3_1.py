import marimo

__generated_with = "0.25.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo

    return (mo,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # TP3 — Exercício 1: exclusão mútua num anel com testemunho

    N processos estão dispostos em anel e partilham um único testemunho (token). Só quem tem o testemunho pode entrar na secção crítica; ao sair, passa-o ao vizinho $(i+1) \bmod N$. Queremos provar que dois processos nunca estão ao mesmo tempo na secção crítica.

    Neste notebook:

    1. construímos o SFOTS proposicional em Z3, parametrizado por N;
    2. mostramos que a k-indução falha para k pequenos e explicamos o contra-exemplo;
    3. provamos a segurança com PDR e com o algoritmo de interpolantes e invariantes (interpolantes calculados via CHCs), verificando os invariantes de forma independente;
    4. estudamos uma variante com regeneração do testemunho, que é insegura;
    5. comparamos PDR, interpolantes e Spacer para N crescente.
    """)
    return


@app.cell
def _():
    import time
    import itertools
    import z3

    return itertools, time, z3


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 1. Parâmetros

    Todos os valores que se podem alterar estão nesta célula:

    | Parâmetro | Significado |
    |---|---|
    | N | número de processos usado nas alíneas 1 a 4 |
    | K_MAX_INDUCAO | maior k testado na k-indução |
    | K_MAX_BMC | profundidade máxima do BMC e do algoritmo de interpolantes |
    | MAX_FRAMES_PDR | número máximo de frames do PDR (pdr_lia.py) |
    | MAX_PASSOS_PDR | número máximo de obrigações tratadas pelo PDR |
    | NS_COMPARACAO | valores de N usados na comparação final |
    """)
    return


@app.cell
def _():
    N = 3
    K_MAX_INDUCAO = 6
    K_MAX_BMC = 20
    MAX_FRAMES_PDR = 30
    MAX_PASSOS_PDR = 5000
    NS_COMPARACAO = [2, 3]

    assert N >= 2, "o anel precisa de pelo menos 2 processos"
    assert all(n >= 2 for n in NS_COMPARACAO)
    return (
        K_MAX_BMC,
        K_MAX_INDUCAO,
        MAX_FRAMES_PDR,
        MAX_PASSOS_PDR,
        N,
        NS_COMPARACAO,
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 2. O SFOTS proposicional

    Cada processo i tem três variáveis booleanas: w_i (à espera), c_i (na secção crítica) e t_i (tem o testemunho). Um estado é uma cópia das 3N variáveis; para descrever traços usamos cópias numeradas $s_0, s_1, \dots$ (as variáveis chamam-se `w0_k`, `c0_k`, ...).

    Estado inicial: todos inativos e só o processo 0 tem o testemunho

    $$I \equiv \bigwedge_i \neg w_i \wedge \neg c_i \;\wedge\; t_0 \wedge \bigwedge_{i>0} \neg t_i$$

    Estado de erro: $E \equiv \bigvee_{i<j} c_i \wedge c_j$.

    A relação de transição é a disjunção de 4N ações (uma por regra e por processo). Seja $j = (i+1) \bmod N$ e "inativo" $\equiv \neg w_i \wedge \neg c_i$:

    | Ação | Guarda | Efeito |
    |---|---|---|
    | pedir$_i$ | inativo | $w_i' = 1$ |
    | entrar$_i$ | $w_i \wedge t_i$ | $w_i' = 0,\ c_i' = 1$ |
    | sair$_i$ | $c_i$ | $c_i' = 0,\ w_i'=0,\ t_i' = 0,\ t_j' = 1$ |
    | passar$_i$ | inativo $\wedge\ t_i$ | $t_i' = 0,\ t_j' = 1$ |
    | regenerar$_i$ (só na variante) | $w_i \wedge \neg t_i$ | $t_i' = 1$ |

    Decisões de modelação:

    - Em cada ação todas as variáveis não mencionadas ficam iguais (frame). Assim só um processo se move, como pede o enunciado; a única exceção é o testemunho do vizinho, que muda no sair e no passar.
    - Na regra sair a guarda é só c_i, como no enunciado. Nos estados acessíveis quem está em c_i tem sempre o testemunho, por isso exigir também t_i não mudaria o comportamento acessível.
    - A regra sair põe t_j' = 1 sem olhar ao valor anterior de t_j. Em estados inacessíveis com dois testemunhos estes podem "fundir-se"; isto só importa para os contra-exemplos da k-indução.
    - Exigimos $N \ge 2$: com N=1 o vizinho é o próprio processo e as regras sair/passar contradizem-se ($t_0'=0$ e $t_0'=1$).
    - Usamos a API do Z3 diretamente (e não o pySMT) porque precisamos do motor de CHCs do Z3 (Spacer) para os interpolantes e para a comparação; assim todas as partes usam as mesmas fórmulas.
    """)
    return


@app.cell
def _(z3):
    def estado(n, k):
        """Cópia k das variáveis de estado: dicionário com listas w, c, t."""
        return {
            "w": [z3.Bool(f"w{i}_{k}") for i in range(n)],
            "c": [z3.Bool(f"c{i}_{k}") for i in range(n)],
            "t": [z3.Bool(f"t{i}_{k}") for i in range(n)],
        }

    def lista_vars(s):
        """Lista plana das variáveis de um estado, pela ordem w, c, t."""
        return s["w"] + s["c"] + s["t"]

    def inicial(n, s):
        return z3.And(
            [z3.Not(s["w"][i]) for i in range(n)]
            + [z3.Not(s["c"][i]) for i in range(n)]
            + [s["t"][0]]
            + [z3.Not(s["t"][i]) for i in range(1, n)]
        )

    def erro(n, s):
        return z3.Or(
            [z3.And(s["c"][i], s["c"][j]) for i in range(n) for j in range(i + 1, n)]
        )

    def mantem(s, s2, alteradas):
        """Frame: todas as variáveis fora de 'alteradas' ficam iguais."""
        return z3.And(
            [
                a == b
                for a, b in zip(lista_vars(s), lista_vars(s2))
                if a.get_id() not in alteradas
            ]
        )

    def acao(s, s2, guarda, efeitos):
        """Ação genérica: guarda, efeitos [(v, v', valor)] e frame do resto."""
        _alteradas = {v.get_id() for v, _, _ in efeitos}
        _efeitos = [v2 == valor for _, v2, valor in efeitos]
        return z3.And([guarda] + _efeitos + [mantem(s, s2, _alteradas)])

    def acoes(n, s, s2, regenera=False):
        """Dicionário nome -> fórmula de cada ação do processo."""
        _res = {}
        for i in range(n):
            j = (i + 1) % n
            w, c, t = s["w"][i], s["c"][i], s["t"][i]
            w2, c2, t2 = s2["w"][i], s2["c"][i], s2["t"][i]
            inativo = z3.And(z3.Not(w), z3.Not(c))
            _res[f"pedir{i}"] = acao(s, s2, inativo, [(w, w2, True)])
            _res[f"entrar{i}"] = acao(
                s, s2, z3.And(w, t), [(w, w2, False), (c, c2, True)]
            )
            _res[f"sair{i}"] = acao(
                s, s2, c,
                [(c, c2, False), (w, w2, False), (t, t2, False),
                 (s["t"][j], s2["t"][j], True)],
            )
            _res[f"passar{i}"] = acao(
                s, s2, z3.And(inativo, t),
                [(t, t2, False), (s["t"][j], s2["t"][j], True)],
            )
            if regenera:
                _res[f"regenerar{i}"] = acao(
                    s, s2, z3.And(w, z3.Not(t)), [(t, t2, True)]
                )
        return _res

    def transicao(n, s, s2, regenera=False):
        return z3.Or(list(acoes(n, s, s2, regenera).values()))

    return acoes, erro, estado, inicial, lista_vars, transicao


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 3. Funções auxiliares

    Funções usadas por todos os algoritmos:

    - mudar de cópia uma fórmula (de s_a para s_b), contar o tamanho de uma fórmula (número de nós distintos da árvore, depois de simplificar) e avaliar estados num modelo;
    - desenhar um traço como uma grelha (linhas = estados, colunas = processos). Em cada casa: "·" inativo, "W" à espera, "C" na secção crítica, e "●" se tem o testemunho;
    - verificar de forma independente um invariante J, com um solver novo, através das três condições

    $$I \to J \qquad J \wedge T \to J' \qquad J \to \neg E$$
    """)
    return


@app.cell
def _(acoes, erro, estado, inicial, lista_vars, mo, transicao, z3):
    def renomeia(f, s_de, s_para):
        return z3.substitute(f, list(zip(lista_vars(s_de), lista_vars(s_para))))

    def tamanho(f):
        """Número de nós distintos da fórmula simplificada."""
        _vistos = set()
        _pilha = [z3.simplify(f)]
        while _pilha:
            _e = _pilha.pop()
            if _e.get_id() in _vistos:
                continue
            _vistos.add(_e.get_id())
            _pilha.extend(_e.children())
        return len(_vistos)

    def valor(m, v):
        return z3.is_true(m.eval(v, model_completion=True))

    def le_estado(m, n, s):
        """Lê um estado de um modelo: dicionário com listas de booleanos."""
        return {k: [valor(m, v) for v in s[k]] for k in ("w", "c", "t")}

    def casa(e, i):
        _txt = "C" if e["c"][i] else ("W" if e["w"][i] else "·")
        return _txt + (" ●" if e["t"][i] else "")

    def nome_acao(n, e1, e2, regenera=False):
        """Descobre que ação leva do estado e1 ao estado e2."""
        _s, _s2 = estado(n, "x"), estado(n, "y")
        _fixa = z3.And(
            [v == b for k in ("w", "c", "t") for v, b in zip(_s[k], e1[k])]
            + [v == b for k in ("w", "c", "t") for v, b in zip(_s2[k], e2[k])]
        )
        for _nome, _f in acoes(n, _s, _s2, regenera).items():
            _sol = z3.Solver()
            _sol.add(_fixa, _f)
            if _sol.check() == z3.sat:
                return _nome
        return "?"

    def grelha_traco(n, traco, regenera=False, titulo=""):
        """Tabela Markdown de um traço (lista de estados lidos)."""
        _cab = "| passo | ação | " + " | ".join(f"P{i}" for i in range(n)) + " |"
        _sep = "|---|---|" + "---|" * n
        _linhas = [_cab, _sep]
        for _k, _e in enumerate(traco):
            _ac = "" if _k == 0 else nome_acao(n, traco[_k - 1], _e, regenera)
            _linhas.append(
                f"| {_k} | {_ac} | " + " | ".join(casa(_e, i) for i in range(n)) + " |"
            )
        return mo.md((f"**{titulo}**\n\n" if titulo else "") + "\n".join(_linhas))

    def verifica_invariante(n, J, regenera=False):
        """J está escrito sobre estado(n, 0). Devolve as três condições."""
        _s0, _s1 = estado(n, 0), estado(n, 1)
        _J1 = renomeia(J, _s0, _s1)

        def _valida(f):
            _sol = z3.Solver()
            _sol.add(z3.Not(f))
            return _sol.check() == z3.unsat

        return {
            "inicial": _valida(z3.Implies(inicial(n, _s0), J)),
            "indutivo": _valida(
                z3.Implies(z3.And(J, transicao(n, _s0, _s1, regenera)), _J1)
            ),
            "seguro": _valida(z3.Implies(J, z3.Not(erro(n, _s0)))),
        }

    def mostra_formula(f, limite=1200):
        _txt = str(z3.simplify(f))
        if len(_txt) > limite:
            _txt = _txt[:limite] + " ..."
        return mo.md(f"```text\n{_txt}\n```")

    return (
        grelha_traco,
        le_estado,
        mostra_formula,
        renomeia,
        tamanho,
        verifica_invariante,
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 4. Testes do modelo e invariante esperado

    Antes de usar os algoritmos confirmamos com asserts o que o enunciado diz:

    - o estado inicial não é de erro;
    - no estado inicial só estão ativas as ações pedir_i (todos inativos) e passar_0 (o único com testemunho);
    - o processo 0 consegue chegar à secção crítica em 2 passos.

    Escrevemos também à mão o invariante que esperamos que os algoritmos descubram:

    $$J_{\text{esp}} \equiv \text{exatamente um } t_i \;\wedge\; \bigwedge_i (c_i \to t_i) \;\wedge\; \bigwedge_i \neg(w_i \wedge c_i)$$

    Se há um só testemunho e só quem o tem está na secção crítica, então no máximo um processo está na secção crítica. Verificamos que $J_{\text{esp}}$ é indutivo; mais à frente usamo-lo para mostrar que os contra-exemplos da k-indução são inacessíveis.
    """)
    return


@app.cell
def _(N, acoes, erro, estado, inicial, mo, transicao, verifica_invariante, z3):
    def invariante_esperado(n, s):
        _um_token = z3.And(
            z3.Or(s["t"]),
            z3.And([z3.Not(z3.And(s["t"][i], s["t"][j]))
                    for i in range(n) for j in range(i + 1, n)]),
        )
        return z3.And(
            [_um_token]
            + [z3.Implies(s["c"][i], s["t"][i]) for i in range(n)]
            + [z3.Not(z3.And(s["w"][i], s["c"][i])) for i in range(n)]
        )

    def acoes_ativas_iniciais(n):
        _s0, _s1 = estado(n, 0), estado(n, 1)
        _ativas = []
        for _nome, _f in acoes(n, _s0, _s1).items():
            _sol = z3.Solver()
            _sol.add(inicial(n, _s0), _f)
            if _sol.check() == z3.sat:
                _ativas.append(_nome)
        return _ativas

    _s0, _s1, _s2 = estado(N, 0), estado(N, 1), estado(N, 2)

    _sol = z3.Solver()
    _sol.add(inicial(N, _s0), erro(N, _s0))
    assert _sol.check() == z3.unsat, "o estado inicial não pode ser de erro"

    ativas_iniciais = acoes_ativas_iniciais(N)
    assert sorted(ativas_iniciais) == sorted(
        [f"pedir{i}" for i in range(N)] + ["passar0"]
    )

    _sol = z3.Solver()
    _sol.add(inicial(N, _s0), transicao(N, _s0, _s1), transicao(N, _s1, _s2), _s2["c"][0])
    assert _sol.check() == z3.sat, "P0 deve entrar na secção crítica em 2 passos"

    verif_esperado = verifica_invariante(N, invariante_esperado(N, estado(N, 0)))
    assert all(verif_esperado.values()), verif_esperado

    mo.md(
        f"Testes passados para N = {N}. Ações ativas no estado inicial: "
        f"{', '.join(ativas_iniciais)}. Invariante esperado: {verif_esperado}."
    )
    return (invariante_esperado,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 5. k-indução (como no TP2)

    Para cada k fazemos dois testes:

    - Caso base: nenhum traço de k estados a partir de I atinge o erro,
    $$I(s_0) \wedge \bigwedge_{p<k-1} T(s_p, s_{p+1}) \wedge \bigvee_{p<k} E(s_p) \ \text{insatisfazível}$$
    - Passo indutivo: k estados seguidos seguros não podem ser seguidos por um estado de erro,
    $$\bigwedge_{p<k} \big(\neg E(s_p) \wedge T(s_p, s_{p+1})\big) \wedge E(s_k) \wedge \bigwedge_{p<q\le k} s_p \ne s_q \ \text{insatisfazível}$$

    A última conjunção impõe traços simples (todos os estados distintos), que é o reforço pedido no enunciado. O passo indutivo não usa o estado inicial, por isso pode partir de estados inacessíveis. Quando é satisfazível, o modelo é um contra-exemplo ao passo indutivo (CTI).

    Primeiro corremos $k = 1, \dots,$ K_MAX_INDUCAO para o N escolhido.
    """)
    return


@app.cell
def _(
    K_MAX_INDUCAO,
    N,
    erro,
    estado,
    inicial,
    itertools,
    le_estado,
    lista_vars,
    mo,
    time,
    transicao,
    z3,
):
    def diferentes(s, s2):
        return z3.Or([a != b for a, b in zip(lista_vars(s), lista_vars(s2))])

    def caso_base(n, k, regenera=False):
        _ss = [estado(n, p) for p in range(k)]
        _sol = z3.Solver()
        _sol.add(inicial(n, _ss[0]))
        _sol.add([transicao(n, _ss[p], _ss[p + 1], regenera) for p in range(k - 1)])
        _sol.add(z3.Or([erro(n, s) for s in _ss]))
        return _sol.check() == z3.unsat

    def passo_indutivo(n, k, regenera=False):
        """Devolve None se o passo é válido, senão o CTI (lista de estados)."""
        _ss = [estado(n, p) for p in range(k + 1)]
        _sol = z3.Solver()
        for _p in range(k):
            _sol.add(z3.Not(erro(n, _ss[_p])), transicao(n, _ss[_p], _ss[_p + 1], regenera))
        _sol.add(erro(n, _ss[k]))
        _sol.add([diferentes(_ss[p], _ss[q]) for p, q in itertools.combinations(range(k + 1), 2)])
        if _sol.check() == z3.unsat:
            return None
        _m = _sol.model()
        return [le_estado(_m, n, s) for s in _ss]

    def k_inducao(n, k, regenera=False):
        _t0 = time.perf_counter()
        _base = caso_base(n, k, regenera)
        _cti = passo_indutivo(n, k, regenera)
        return {"k": k, "base": _base, "cti": _cti, "tempo": time.perf_counter() - _t0}

    resultados_kind = [k_inducao(N, _k) for _k in range(1, K_MAX_INDUCAO + 1)]

    assert all(r["base"] for r in resultados_kind), "o caso base nunca deve falhar"
    assert all(r["cti"] is not None for r in resultados_kind), "esperava falha para k pequeno"

    _linhas = ["| k | caso base | passo indutivo | tempo (s) |", "|---|---|---|---|"]
    for _r in resultados_kind:
        _linhas.append(
            f"| {_r['k']} | {'válido' if _r['base'] else 'FALHA'} | "
            f"{'válido' if _r['cti'] is None else 'falha (CTI)'} | {_r['tempo']:.3f} |"
        )
    mo.md(f"k-indução para N = {N}:\n\n" + "\n".join(_linhas))
    return (resultados_kind,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 5.1 O contra-exemplo e porque não é acessível

    Mostramos o CTI para k=1 e para o maior k testado. Para cada estado do CTI avaliamos o invariante esperado $J_{\text{esp}}$ da secção 4. Como $J_{\text{esp}}$ é verdadeiro no estado inicial e é preservado por T, todos os estados acessíveis o satisfazem. Logo, se o primeiro estado do CTI viola $J_{\text{esp}}$, o CTI inteiro é inacessível: é um traço que só existe porque o passo indutivo esquece o estado inicial.

    Tipicamente o CTI começa num estado com dois testemunhos (ou com um processo na secção crítica sem testemunho). Com dois testemunhos, os dois donos podem entrar na secção crítica. Como o espaço de estados inacessíveis contém caminhos simples longos, aumentar $k$ só empurra o estado "mau" para mais longe no passado.
    """)
    return


@app.cell
def _(N, estado, grelha_traco, invariante_esperado, mo, resultados_kind, z3):
    def satisfaz_esperado(n, e):
        _s = estado(n, "e")
        _fixa = [v == b for k in ("w", "c", "t") for v, b in zip(_s[k], e[k])]
        _sol = z3.Solver()
        _sol.add(_fixa + [invariante_esperado(n, _s)])
        return _sol.check() == z3.sat

    def explica_cti(n, r):
        _cti = r["cti"]
        _ok = [satisfaz_esperado(n, e) for e in _cti]
        assert not _ok[0], "o primeiro estado do CTI deve ser inacessível"
        _txt = (
            f"Estados do CTI que satisfazem J_esp: {_ok}. "
            f"O estado 0 tem {sum(_cti[0]['t'])} testemunho(s), logo é inacessível."
        )
        return mo.vstack([grelha_traco(n, _cti, titulo=f"CTI para k = {r['k']}"), mo.md(_txt)])

    mo.hstack(
        [explica_cti(N, resultados_kind[0]), explica_cti(N, resultados_kind[-1])],
        justify="start",
        gap=3,
    )
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 6. PDR com o pdr_lia.py

    Usamos a implementação PDR do repositório da disciplina (pdr_lia.py). Esse ficheiro é um notebook marimo; carregamo-lo com app.embed() e tiramos de lá a classe PDR, a classe CFA e a função e_modelo.

    O pdr_lia.py trabalha com CHCs sobre inteiros, descritas por um CFA (locais e ramos com relações $\tau(X, X')$). Por isso traduzimos o nosso SFOTS:

    | SFOTS booleano | CFA do pdr_lia.py |
    |---|---|
    | variável $w_i$, $c_i$, $t_i$ | variável inteira com valor 0 ou 1 |
    | estado inicial $I$ | ramo system → ciclo com $X' = $ valores iniciais |
    | transição $T$ | ramo ciclo → ciclo com $0 \le X \le 1 \wedge T$ |
    | erro $E$ | ramo ciclo → error com $0 \le X \le 1 \wedge E \wedge X' = X$ |

    A restrição $0 \le X \le 1$ impede o PDR de considerar valores inteiros que não correspondem a booleanos.

    Atenção à leitura do resultado: o pdr_lia.py responde sobre as CHCs. "sat" quer dizer que as CHCs têm modelo, logo o sistema é seguro, e o modelo de $P_{\text{ciclo}}$ é o invariante. "unsat" quer dizer que o erro é alcançável, e o resultado é o caminho no CFA, que concretizamos num traço.

    Para a verificação independente traduzimos o invariante de volta para booleanos (cada inteiro x passa a $\text{If}(x_{\text{bool}}, 1, 0)$) e usamos a função da secção 3.
    """)
    return


@app.cell
async def _(mo):
    import importlib.util

    _caminho = mo.notebook_dir() / "pdr_lia.py"
    assert _caminho.exists(), "copia o pdr_lia.py para a pasta deste notebook"
    _spec = importlib.util.spec_from_file_location("pdr_lia", _caminho)
    _modulo = importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(_modulo)
    _embebido = await _modulo.app.embed()

    PDR = _embebido.defs["PDR"]
    CFA = _embebido.defs["CFA"]
    e_modelo = _embebido.defs["e_modelo"]
    concretiza = _embebido.defs["concretiza"]
    return CFA, PDR, concretiza, e_modelo


@app.cell
def _(CFA, PDR, concretiza, e_modelo, estado, time, z3):
    def cfa_anel(n, regenera=False):
        """Traduz o SFOTS do anel para um CFA inteiro do pdr_lia.py."""
        _nomes = [f"{k}{i}" for k in "wct" for i in range(n)]
        _X = {m: z3.Int(m) for m in _nomes}
        _Xp = {m: z3.Int(m + "'") for m in _nomes}

        def _acao(guarda, efeitos):
            return z3.And([guarda]
                          + [_Xp[m] == v for m, v in efeitos.items()]
                          + [_Xp[m] == _X[m] for m in _nomes if m not in efeitos])

        _acoes = []
        for i in range(n):
            j = (i + 1) % n
            w, c, t = _X[f"w{i}"], _X[f"c{i}"], _X[f"t{i}"]
            inativo = z3.And(w == 0, c == 0)
            _acoes.append(_acao(inativo, {f"w{i}": 1}))
            _acoes.append(_acao(z3.And(w == 1, t == 1), {f"w{i}": 0, f"c{i}": 1}))
            _acoes.append(_acao(c == 1, {f"c{i}": 0, f"w{i}": 0, f"t{i}": 0, f"t{j}": 1}))
            _acoes.append(_acao(z3.And(inativo, t == 1), {f"t{i}": 0, f"t{j}": 1}))
            if regenera:
                _acoes.append(_acao(z3.And(w == 1, t == 0), {f"t{i}": 1}))

        _dominio = z3.And([z3.And(0 <= v, v <= 1) for v in _X.values()])
        _init = z3.And([_Xp[m] == (1 if m == "t0" else 0) for m in _nomes])
        _erro = z3.Or([z3.And(_X[f"c{i}"] == 1, _X[f"c{j}"] == 1)
                       for i in range(n) for j in range(i + 1, n)])
        _ramos = {
            ("system", "ciclo"): _init,
            ("ciclo", "ciclo"): z3.And(_dominio, z3.Or(_acoes)),
            ("ciclo", "error"): z3.And(_dominio, _erro,
                                       z3.And([_Xp[m] == _X[m] for m in _nomes])),
        }
        return CFA(_nomes, _ramos, f"anel com testemunho, N = {n}")

    def para_booleanos(n, f):
        """Troca cada inteiro x por If(x_0, 1, 0), com x_0 a variável booleana de estado(n, 0)."""
        _s0 = estado(n, 0)
        _pares = [(z3.Int(f"{k}{i}"), z3.If(_s0[k][i], 1, 0))
                  for k in "wct" for i in range(n)]
        return z3.simplify(z3.substitute(f, _pares))

    def traco_de_caminho(n, S, caminho):
        """Caminho do CFA -> lista de estados (sem o local system e sem o local error)."""
        _linhas = concretiza(S, caminho)[1:-1]
        return [{k: [_l[f"{k}{i}"] == 1 for i in range(n)] for k in "wct"} for _l in _linhas]

    def pdr(n, regenera=False, max_frames=30, max_passos=5000):
        _t0 = time.perf_counter()
        _S = cfa_anel(n, regenera)
        _p = PDR(_S, max_N=max_frames, max_passos=max_passos)
        _r, _test = _p.resolve()
        _res = {"iteracoes": _p.N, "lemas": len(_p.lemas["ciclo"]),
                "obrigacoes": _p.passos, "invariante": None, "traco": None}
        if _r == "sat":
            assert e_modelo(_S, _test), "o modelo devolvido tem de satisfazer as CHCs"
            _res.update(resultado="seguro", invariante=para_booleanos(n, _test["ciclo"]))
        elif _r == "unsat":
            _res.update(resultado="inseguro", traco=traco_de_caminho(n, _S, _test))
        else:
            _res.update(resultado="desconhecido")
        _res["tempo"] = time.perf_counter() - _t0
        return _res

    return (pdr,)


@app.cell
def _(
    MAX_FRAMES_PDR,
    MAX_PASSOS_PDR,
    N,
    mo,
    mostra_formula,
    pdr,
    tamanho,
    verifica_invariante,
):
    res_pdr = pdr(N, max_frames=MAX_FRAMES_PDR, max_passos=MAX_PASSOS_PDR)
    assert res_pdr["resultado"] == "seguro"

    verif_pdr = verifica_invariante(N, res_pdr["invariante"])
    assert all(verif_pdr.values()), verif_pdr

    mo.vstack([
        mo.md(
            f"PDR (pdr_lia.py) com N = {N}: {res_pdr['resultado']} em {res_pdr['tempo']:.1f} s, "
            f"{res_pdr['iteracoes']} frames, {res_pdr['obrigacoes']} obrigações tratadas, "
            f"{res_pdr['lemas']} lemas, {tamanho(res_pdr['invariante'])} nós. "
            f"Verificação independente: {verif_pdr}."
        ),
        mostra_formula(res_pdr["invariante"]),
    ])
    return (res_pdr,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 7. Interpolantes e invariantes, com interpolantes via CHCs

    Algoritmo de McMillan (interpolantes e invariantes). Para cada profundidade k:

    1. BMC: se $I(s_0) \wedge T^{k} \wedge \bigvee_p E(s_p)$ é satisfazível, há um traço de erro real.
    2. Caso contrário, começamos com R = I e repetimos:
        - $A \equiv R(s_0) \wedge T(s_0,s_1)$ e $B \equiv T(s_1,\dots,s_k) \wedge \bigvee_{p=1}^{k} E(s_p)$;
        - se $A \wedge B$ é satisfazível (e $R \ne I$), a sobre-aproximação foi longe de mais: aumentamos k;
        - senão calculamos um interpolante C(s_1) de (A, B), levamo-lo para s_0, e se $C \to R$ então R é um invariante indutivo; senão $R \leftarrow R \vee C$.

    Cálculo do interpolante via CHCs: procuramos um predicado P sobre as variáveis partilhadas s_1 tal que

    $$\forall s_0 s_1.\ A(s_0,s_1) \to P(s_1) \qquad\qquad \forall s_1 \dots s_k.\ P(s_1) \wedge B(s_1,\dots,s_k) \to \bot$$

    Qualquer solução destas duas cláusulas de Horn é um interpolante. Resolvemo-las com o solver HORN do Z3 (Spacer) e lemos P do modelo.

    As iterações contadas são o número de interpolantes calculados; registamos também o k final.
    """)
    return


@app.cell
def _(
    erro,
    estado,
    inicial,
    le_estado,
    lista_vars,
    renomeia,
    time,
    transicao,
    z3,
):
    def sem_quantificadores(f):
        """Os modelos do Spacer podem ter 'exists' locais: eliminamo-los."""
        return z3.simplify(z3.Tactic("qe")(f).as_expr())

    def interpolante_chc(A, B, partilhadas, nome="P"):
        """Interpolante de (A, B) sobre 'partilhadas', calculado como CHC."""
        _P = z3.Function(nome, *([z3.BoolSort()] * len(partilhadas)), z3.BoolSort())
        def _vars(f):
            _d = {v.get_id(): v for v in z3.z3util.get_vars(f)}
            _d.update({v.get_id(): v for v in partilhadas})
            return list(_d.values())

        _sol = z3.SolverFor("HORN")
        _sol.add(z3.ForAll(_vars(A), z3.Implies(A, _P(*partilhadas))))
        _sol.add(z3.ForAll(_vars(B), z3.Implies(z3.And(_P(*partilhadas), B), False)))
        _r = _sol.check()
        assert _r == z3.sat, f"A ∧ B devia ser insatisfazível ({_r}, {_sol.reason_unknown()})"
        return sem_quantificadores(_sol.model().eval(_P(*partilhadas)))

    def bmc(n, k, regenera=False):
        """Procura um traço de erro com exatamente k transições."""
        _ss = [estado(n, p) for p in range(k + 1)]
        _sol = z3.Solver()
        _sol.add(inicial(n, _ss[0]))
        _sol.add([transicao(n, _ss[p], _ss[p + 1], regenera) for p in range(k)])
        _sol.add(erro(n, _ss[k]))
        if _sol.check() == z3.sat:
            _m = _sol.model()
            return [le_estado(_m, n, s) for s in _ss]
        return None

    def bmc_minimo(n, kmax, regenera=False):
        for _k in range(kmax + 1):
            _t = bmc(n, _k, regenera)
            if _t is not None:
                return _t
        return None

    def interpolantes(n, regenera=False, kmax=20):
        _t0 = time.perf_counter()
        _iter = 0

        def resultado(estado_final, inv=None, traco=None, k=0):
            return {"resultado": estado_final, "invariante": inv, "traco": traco,
                    "iteracoes": _iter, "k": k, "tempo": time.perf_counter() - _t0}

        _s0 = estado(n, 0)
        _traco = bmc(n, 0, regenera)
        if _traco is not None:
            return resultado("inseguro", traco=_traco)

        for _k in range(1, kmax + 1):
            _traco = bmc(n, _k, regenera)
            if _traco is not None:
                return resultado("inseguro", traco=_traco, k=_k)
            _ss = [estado(n, p) for p in range(_k + 1)]
            _B = z3.And(
                [transicao(n, _ss[p], _ss[p + 1], regenera) for p in range(1, _k)]
                + [z3.Or([erro(n, _ss[p]) for p in range(1, _k + 1)])]
            )
            _R = inicial(n, _s0)
            while True:
                _A = z3.And(_R, transicao(n, _s0, _ss[1], regenera))
                _sol = z3.Solver()
                _sol.add(_A, _B)
                if _sol.check() == z3.sat:
                    break  # sobre-aproximação demasiado larga: aumentar k
                _C = interpolante_chc(_A, _B, lista_vars(_ss[1]), f"P{_iter}")
                _iter += 1
                _C0 = renomeia(_C, _ss[1], _s0)
                _sol = z3.Solver()
                _sol.add(_C0, z3.Not(_R))
                if _sol.check() == z3.unsat:
                    return resultado("seguro", inv=_R, k=_k)
                _R = z3.simplify(z3.Or(_R, _C0))
        return resultado("desconhecido", k=kmax)

    return bmc_minimo, interpolantes, sem_quantificadores


@app.cell
def _(
    K_MAX_BMC,
    N,
    interpolantes,
    mo,
    mostra_formula,
    tamanho,
    verifica_invariante,
):
    res_itp = interpolantes(N, kmax=K_MAX_BMC)
    assert res_itp["resultado"] == "seguro"

    verif_itp = verifica_invariante(N, res_itp["invariante"])
    assert all(verif_itp.values()), verif_itp

    mo.vstack([
        mo.md(
            f"Interpolantes com N = {N}: {res_itp['resultado']} em {res_itp['tempo']:.2f} s, "
            f"{res_itp['iteracoes']} interpolantes, k final = {res_itp['k']}, "
            f"{tamanho(res_itp['invariante'])} nós. Verificação independente: {verif_itp}."
        ),
        mostra_formula(res_itp["invariante"]),
    ])
    return (res_itp,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 8. Spacer (o problema inteiro como CHCs)

    Para a comparação da alínea 5 usamos também o Spacer diretamente. A segurança do sistema é equivalente à existência de um predicado Inv que satisfaz

    $$I(s) \to Inv(s) \qquad Inv(s) \wedge T(s,s') \to Inv(s') \qquad Inv(s) \wedge E(s) \to \bot$$

    Usamos a interface Fixedpoint do Z3 com o motor spacer: a interrogação "$Inv \wedge E$ é derivável?" responde unsat quando o sistema é seguro, e nesse caso pedimos a interpretação de Inv (o invariante). Como número de iterações usamos a profundidade máxima atingida pelo Spacer (estatística "SPACER max depth").
    """)
    return


@app.cell
def _(
    erro,
    estado,
    inicial,
    lista_vars,
    sem_quantificadores,
    time,
    transicao,
    z3,
):
    def spacer(n, regenera=False):
        _t0 = time.perf_counter()
        _s0, _s1 = estado(n, 0), estado(n, 1)
        _vs0, _vs1 = lista_vars(_s0), lista_vars(_s1)
        _Inv = z3.Function("Inv", *([z3.BoolSort()] * len(_vs0)), z3.BoolSort())
        _fp = z3.Fixedpoint()
        _fp.set(engine="spacer")
        _fp.register_relation(_Inv)
        _fp.declare_var(*(_vs0 + _vs1))
        _fp.rule(_Inv(*_vs0), inicial(n, _s0))
        _fp.rule(_Inv(*_vs1), [_Inv(*_vs0), transicao(n, _s0, _s1, regenera)])
        _r = _fp.query(z3.And(_Inv(*_vs0), erro(n, _s0)))
        _stats = {k: v for k, v in _fp.statistics()}
        _prof = _stats.get("SPACER max depth", 0)
        if _r == z3.unsat:
            _cobertura = _fp.get_cover_delta(-1, _Inv)
            _inv = sem_quantificadores(z3.substitute_vars(_cobertura, *_vs0))
            return {"resultado": "seguro", "invariante": _inv, "iteracoes": _prof,
                    "tempo": time.perf_counter() - _t0}
        return {"resultado": "inseguro" if _r == z3.sat else "desconhecido",
                "invariante": None, "iteracoes": _prof, "tempo": time.perf_counter() - _t0}

    return (spacer,)


@app.cell
def _(N, mo, mostra_formula, spacer, tamanho, verifica_invariante):
    res_spacer = spacer(N)
    assert res_spacer["resultado"] == "seguro"

    verif_spacer = verifica_invariante(N, res_spacer["invariante"])
    assert all(verif_spacer.values()), verif_spacer

    mo.vstack([
        mo.md(
            f"Spacer com N = {N}: {res_spacer['resultado']} em {res_spacer['tempo']:.2f} s, "
            f"profundidade {res_spacer['iteracoes']}, {tamanho(res_spacer['invariante'])} nós. "
            f"Verificação independente: {verif_spacer}."
        ),
        mostra_formula(res_spacer["invariante"]),
    ])
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 9. Variante com regeneração do testemunho

    Juntamos a ação regenerar_i: um processo à espera e sem testemunho pode criar um testemunho novo ("recuperação de perda"). Com isto podem existir dois testemunhos ao mesmo tempo e dois processos podem entrar na secção crítica.

    Corremos os dois algoritmos (PDR do pdr_lia.py e interpolantes), que devem dar "inseguro", e apresentamos o traço de erro mínimo obtido com BMC (procuramos $k = 0, 1, 2, \dots$ e paramos no primeiro traço). Confirmamos que o último estado do traço é de erro.
    """)
    return


@app.cell
def _(
    K_MAX_BMC,
    MAX_FRAMES_PDR,
    MAX_PASSOS_PDR,
    N,
    bmc_minimo,
    grelha_traco,
    interpolantes,
    mo,
    pdr,
):
    res_pdr_var = pdr(N, regenera=True, max_frames=MAX_FRAMES_PDR, max_passos=MAX_PASSOS_PDR)
    res_itp_var = interpolantes(N, regenera=True, kmax=K_MAX_BMC)
    traco_bmc_var = bmc_minimo(N, K_MAX_BMC, regenera=True)

    assert res_pdr_var["resultado"] == "inseguro"
    assert res_itp_var["resultado"] == "inseguro"
    assert traco_bmc_var is not None
    assert sum(traco_bmc_var[-1]["c"]) >= 2, "o último estado tem de ser de erro"

    mo.vstack([
        mo.md(
            f"Variante com N = {N}: PDR → {res_pdr_var['resultado']} "
            f"({res_pdr_var['tempo']:.2f} s, traço com {len(res_pdr_var['traco'])} estados); "
            f"interpolantes → {res_itp_var['resultado']} "
            f"({res_itp_var['tempo']:.2f} s, erro à profundidade {res_itp_var['k']})."
        ),
        mo.hstack([
            grelha_traco(N, traco_bmc_var, regenera=True, titulo="Traço de erro mínimo (BMC)"),
            grelha_traco(N, res_pdr_var["traco"], regenera=True, titulo="Traço encontrado pelo PDR"),
        ], justify="start", gap=3),
    ])
    return res_itp_var, res_pdr_var, traco_bmc_var


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 10. Comparação para N crescente

    Para cada N em NS_COMPARACAO corremos os três algoritmos sobre o sistema original e registamos o tempo, o número de iterações e a dimensão do invariante. Cada invariante é verificado de forma independente antes de entrar na tabela.

    | Algoritmo | Iterações | Dimensão do invariante |
    |---|---|---|
    | PDR (pdr_lia.py) | número de frames | número de lemas |
    | Interpolantes | número de interpolantes calculados | nós da fórmula |
    | Spacer | profundidade máxima atingida | nós da fórmula |

    Os valores por omissão são N = 2 e 3. Com N = 4 o PDR do pdr_lia.py e o algoritmo de interpolantes ficam bastante mais lentos (podem demorar alguns minutos).
    """)
    return


@app.cell
def _(
    K_MAX_BMC,
    MAX_FRAMES_PDR,
    MAX_PASSOS_PDR,
    NS_COMPARACAO,
    interpolantes,
    mo,
    pdr,
    spacer,
    tamanho,
    verifica_invariante,
):
    def corre_todos(n):
        _a = pdr(n, max_frames=MAX_FRAMES_PDR, max_passos=MAX_PASSOS_PDR)
        _b = interpolantes(n, kmax=K_MAX_BMC)
        _c = spacer(n)
        for _nome, _x in (("pdr", _a), ("itp", _b), ("spacer", _c)):
            assert _x["resultado"] == "seguro", (_nome, n)
            assert all(verifica_invariante(n, _x["invariante"]).values()), (_nome, n)
        return {
            "N": n,
            "pdr": (_a["tempo"], _a["iteracoes"], _a["lemas"]),
            "itp": (_b["tempo"], _b["iteracoes"], tamanho(_b["invariante"])),
            "spacer": (_c["tempo"], _c["iteracoes"], tamanho(_c["invariante"])),
        }

    comparacao = [corre_todos(n) for n in NS_COMPARACAO]

    _linhas = [
        "| N | PDR tempo (s) | PDR frames | PDR lemas "
        "| Itp tempo (s) | Itp interpolantes | Itp nós "
        "| Spacer tempo (s) | Spacer prof. | Spacer nós |",
        "|---" * 10 + "|",
    ]
    for _r in comparacao:
        _p, _i, _s = _r["pdr"], _r["itp"], _r["spacer"]
        _linhas.append(
            f"| {_r['N']} | {_p[0]:.2f} | {_p[1]} | {_p[2]} "
            f"| {_i[0]:.2f} | {_i[1]} | {_i[2]} "
            f"| {_s[0]:.2f} | {_s[1]} | {_s[2]} |"
        )
    mo.md("\n".join(_linhas))
    return (comparacao,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 11. Discussão

    k-indução. O caso base é sempre válido (o sistema é seguro), mas o passo indutivo falha para k pequenos porque parte de estados inacessíveis: dois testemunhos, ou alguém na secção crítica sem testemunho. Mesmo com traços simples, o k necessário é o comprimento do maior caminho simples na zona inacessível que leva ao erro. Em testes à parte, com N = 2 a k-indução só funciona a partir de k = 5, e com N = 3 ainda falha com k = 40. A propriedade não é indutiva sozinha; precisa de ser reforçada.

    PDR (pdr_lia.py). Encontra esse reforço de forma automática: cada estado mau que se prova não ser alcançável a partir do estado inicial vira um lema que o exclui. É uma versão didática (sem indução relativa, com uma pilha de obrigações), por isso precisa de muitos lemas e é mais lento do que o Spacer, mas converge e o modelo passa na verificação independente.

    Interpolantes. Para este sistema basta k = 1: a cada iteração o interpolante acrescenta os estados alcançáveis num passo, e o algoritmo pára quando o conjunto deixa de crescer. Por isso o número de iterações acompanha a profundidade do espaço de estados alcançáveis, e o invariante, que é uma disjunção de interpolantes, cresce muito depressa com N (em testes à parte: cerca de 58, 300 e 1200 nós para N = 2, 3, 4).

    Spacer. É uma implementação otimizada de PDR para CHCs. Foi sempre o mais rápido e deu os invariantes mais pequenos.

    Variante com regeneração. A ação regenerar quebra o invariante "um só testemunho". Os dois algoritmos encontram traços de erro; no traço mínimo que o BMC encontrou, o processo 2 pede, regenera um testemunho e entra, e o processo 0 (dono do testemunho original) também entra.

    Interpretações escolhidas:

    - O pdr_lia.py trabalha com inteiros e CFAs; traduzimos as variáveis booleanas para inteiros 0/1 com um CFA de um só local de ciclo (secção 6).
    - "Número de iterações" e "dimensão do invariante" não estão definidos no enunciado; usamos as medidas da tabela da secção 10.
    - Os tempos dependem da máquina e variam um pouco entre execuções.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 12. Conclusões

    - O SFOTS do anel com testemunho é seguro, mas a propriedade de exclusão mútua não é indutiva: a k-indução simples falha para $k$ pequenos.
    - PDR (pdr_lia.py), interpolantes via CHCs e Spacer provam a segurança; os três invariantes passam na verificação independente.
    - Com regeneração do testemunho o sistema é inseguro e os algoritmos encontram o traço de erro.

    Tabela de resultados (gerada a partir das secções anteriores):
    """)
    return


@app.cell
def _(
    N,
    comparacao,
    mo,
    res_itp,
    res_itp_var,
    res_pdr,
    res_pdr_var,
    resultados_kind,
    traco_bmc_var,
):
    _maior = comparacao[-1]
    _linhas = [
        "| Questão | Resultado |",
        "|---|---|",
        f"| k-indução, N = {N}, k = 1..{len(resultados_kind)} | passo indutivo falha em todos (CTIs inacessíveis) |",
        f"| PDR (pdr_lia.py), N = {N} | seguro, {res_pdr['iteracoes']} frames, {res_pdr['lemas']} lemas, {res_pdr['tempo']:.1f} s |",
        f"| Interpolantes, N = {N} | seguro, {res_itp['iteracoes']} interpolantes, k = {res_itp['k']}, {res_itp['tempo']:.2f} s |",
        f"| Variante: PDR | {res_pdr_var['resultado']} |",
        f"| Variante: interpolantes | {res_itp_var['resultado']} |",
        f"| Variante: traço BMC mínimo | {len(traco_bmc_var) - 1} transições |",
        f"| Maior N comparado ({_maior['N']}) | PDR {_maior['pdr'][0]:.2f} s, "
        f"interpolantes {_maior['itp'][0]:.2f} s, Spacer {_maior['spacer'][0]:.2f} s |",
    ]
    mo.md("\n".join(_linhas))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Utilização de LLM

    Este trabalho contou com o auxílio de um modelo de linguagem (LLM) para esclarecimento de dúvidas teóricas/praticas e de implementação em Z3, revisão e organização do código/texto, e formatação em Markdown/LaTeX.

    * Conversa de apoio: https://share.gemini.google/KqSkbKZ56Jxc
    """)
    return


if __name__ == "__main__":
    app.run()
