# /// script
# requires-python = ">=3.14"
# dependencies = [
#     "marimo>=0.24.2",
#     "z3-solver>=4.13",
# ]
# ///

import marimo

__generated_with = "0.25.0"
app = marimo.App(width="medium")


@app.cell
def _():
    import math, time
    import marimo as mo
    import z3

    return math, mo, time, z3


@app.cell
def _(mo):
    mo.md(r"""
    #TP3.2

    ##Grupo 19
    João Pontes, A111657

    João Paulo, A110393

    ```python
    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```

    Variáveis inteiras sem sinal de $w$ bits; erro = "overflow" em $s+t$.

    **Invariante-chave.** No início de cada iteração, $t = 2r+1$ e $s=(r+1)^2$.
    Assim, o ciclo termina com $r^2 \le n < (r+1)^2$, e a soma crítica
    $s+t$ (com $t$ já atualizado) vale $(r+2)^2$ (aqui $r$ é o valor antes da iteração).
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 1. O CFA (R1)

    **Semântica escolhida.** Cada local $\ell$ tem um comando funcional
    $\mathsf{T}_\ell(\mathsf X,\mathsf X')$ com $\mathsf X=(n,r,s,t)$. Depois de
    o executar, o controlo segue pelo ramo $\ell\to\ell'$ cuja guarda
    $\mathsf{sw}_{\ell,\ell'}(\mathsf X')$ é verdadeira. As guardas são
    avaliadas **no estado resultante** do comando e, em cada local, são
    mutuamente exclusivas e exaustivas. Assim:

    $$\mathsf{wp}_\ell(Q)(\mathsf X) \;=\; \forall \mathsf X'.\;\mathsf T_\ell(\mathsf X,\mathsf X') \to \bigwedge_{\ell'} \big(\mathsf{sw}_{\ell,\ell'}(\mathsf X') \to Q_{\ell'}(\mathsf X')\big)$$

    Como os comandos são deterministas, `wp` substitui $\mathsf X'$ pela
    expressão do comando.

    **Locais.** `system` (inicialização), `loop` (cabeça do ciclo), `body`
    (`r, t := r+1, t+2`), `add` (`s := s+t`), `stop` e `error`. O corpo do ciclo
    tem **dois locais** para respeitar a ordem das atribuições: o teste de
    "overflow" é a guarda de saída de `body`, avaliada depois de `t` ser
    atualizado e antes de `s := s+t` ser executado.

    **Codificação do "overflow" em `BitVec`.** Uso vetores de largura
    $W = 2w+2$ e restrinjo os valores de entrada a $[0,2^w-1]$. Com isto, nenhuma
    operação dá a volta: $s+t < 2^{w+1}$, e $r^2$ e $(r+1)^2$ ficam abaixo de
    $2^{2w+1}$ na pós-condição. Por isso, o erro é a comparação explícita
    $s+t > 2^w-1$, igual à de `Int`. Preferimos esta opção a `BVAddNoOverflow`
    porque esse predicado não protege `r*r` na pós-condição.
    """)
    return


@app.cell
def _(z3):
    class CFA:
        """CFA do programa da raiz quadrada.
        Semântica de cada local l: executa o comando T_l(X,X') e, sobre o estado
        resultante X', escolhe o ramo l -> l' cuja guarda sw_{l,l'}(X') é verdadeira."""

        LOCAIS = ["system", "loop", "body", "add", "stop", "error"]
        VARS = ["n", "r", "s", "t"]

        def __init__(self, w, B, tipo="BitVec"):
            assert w % 2 == 0
            self.w, self.B, self.tipo = w, B, tipo
            self.MAX = 2**w - 1
            # BitVec: largura 2w+2 -> nem s+t (< 2^(w+1)) nem r^2, (r+1)^2 (< 2^(2w+1)) dão a volta
            self.W = 2 * w + 2
            self.sort = z3.BitVecSort(self.W) if tipo == "BitVec" else z3.IntSort()

        # --- auxiliares dependentes do tipo ---
        def const(self, v):
            return z3.BitVecVal(v, self.W) if self.tipo == "BitVec" else z3.IntVal(v)

        def le(self, a, b):
            return z3.ULE(a, b) if self.tipo == "BitVec" else a <= b

        def lt(self, a, b):
            return z3.ULT(a, b) if self.tipo == "BitVec" else a < b

        def vars(self, suf=""):
            return [z3.Const(v + suf, self.sort) for v in self.VARS]

        def domain(self, X):
            """Os valores cabem em w bits sem sinal."""
            return z3.And([z3.And(self.le(self.const(0), x), self.le(x, self.const(self.MAX))) for x in X])

        # --- especificação ---
        def pre(self, X):
            n = X[0]
            return z3.And(self.domain(X), self.le(self.const(0), n), self.lt(n, self.const(self.B)))

        def post(self, X):
            n, r = X[0], X[1]
            return z3.And(self.le(r * r, n), self.lt(n, (r + 1) * (r + 1)))

        def overflow(self, X):
            n, r, s, t = X
            return self.lt(self.const(self.MAX), s + t)

        # --- comandos (funcionais): devolvem X' ---
        def command(self, l, X):
            n, r, s, t = X
            k = self.const
            return {
                "system": [n, k(0), k(1), k(1)],          # r, s, t = 0, 1, 1
                "loop":   [n, r, s, t],                     # skip (cabeça do ciclo)
                "body":   [n, r + 1, s, t + 2],             # r, t = r+1, t+2
                "add":    [n, r, s + t, t],                 # s = s + t  (t já atualizado)
                "stop":   [n, r, s, t],
                "error":  [n, r, s, t],
            }[l]

        def T(self, l, X, Xp):
            return z3.And([a == b for a, b in zip(Xp, self.command(l, X))])

        # --- ramos e guardas (avaliadas no estado depois do comando) ---
        def branches(self):
            return {
                "system": {"loop": lambda X: z3.BoolVal(True)},
                "loop":   {"body": lambda X: self.le(X[2], X[0]),          # s <= n
                           "stop": lambda X: z3.Not(self.le(X[2], X[0]))},  # s >  n
                "body":   {"add":   lambda X: z3.Not(self.overflow(X)),     # s+t <= 2^w-1
                           "error": lambda X: self.overflow(X)},            # s+t >  2^w-1
                "add":    {"loop": lambda X: z3.BoolVal(True)},
                "stop":   {},
                "error":  {},
            }

        def sw(self, l, lp, X):
            return self.branches()[l][lp](X)

        def wp(self, l, Q):
            """wp_l(Q)(X) = AND_{l'} ( sw_{l,l'}(cmd_l(X)) -> Q[l'](cmd_l(X)) ).
            Q: dicionário local -> função que recebe a lista X e devolve fórmula."""
            X = self.vars()
            Xp = self.command(l, X)
            return z3.simplify(z3.And([z3.Implies(g(Xp), Q[lp](Xp)) for lp, g in self.branches()[l].items()]))

        def table(self):
            txt = {
                "system": "r, s, t := 0, 1, 1",
                "loop": "skip",
                "body": "r, t := r+1, t+2",
                "add": "s := s + t",
                "stop": "—",
                "error": "—",
            }
            gtxt = {
                ("system", "loop"): "True", ("loop", "body"): "s ≤ n", ("loop", "stop"): "s > n",
                ("body", "add"): f"s + t ≤ {self.MAX}", ("body", "error"): f"s + t > {self.MAX}",
                ("add", "loop"): "True",
            }
            linhas = []
            for l in self.LOCAIS:
                for lp in self.branches()[l]:
                    linhas.append({"local": l, "comando T_l": txt[l], "→": lp, "guarda sw": gtxt[(l, lp)]})
            return linhas

    return (CFA,)


@app.cell
def _(CFA, mo):
    _cfa = CFA(8, 225)
    mo.vstack([
        mo.md("**Tabela do CFA** (exemplo com $w=8$, $B=225$)"),
        mo.ui.table(_cfa.table(), selection=None),
        mo.mermaid("""
    graph TD
      system -- True --> loop
      loop -- "s <= n" --> body
      loop -- "s > n" --> stop
      body -- "s+t <= 2^w-1" --> add
      body -- "s+t > 2^w-1" --> error
      add -- True --> loop
    """),
    ])
    return


@app.cell
def _(mo):
    mo.md(r"""
    ### Transformadores `wp` de cada local

    Como exemplo, aplica-se `wp` à família $P$ do invariante escrito à mão
    (definido mais abaixo, na secção 3) e mostra-se $\mathsf{wp}_\ell(P)$ para cada
    local. Verifica-se, também, que $P_\ell \Rightarrow \mathsf{wp}_\ell(P)$, que é
    exatamente a condição do sistema orientado às pré-condições.
    """)
    return


@app.cell
def _(CFA, manualinvariant, mo, z3):
    _cfa = CFA(8, 225, "Int")
    _P = manualinvariant(_cfa)
    _Q = {l: (lambda X, l=l: z3.substitute(_P[l], *zip(_cfa.vars(), X))) for l in _cfa.LOCAIS}
    _linhas = []
    for _l in ["system", "loop", "body", "add"]:
        _wp = _cfa.wp(_l, _Q)
        _s = z3.Solver(); _s.add(z3.Not(z3.Implies(_P[_l], _wp)))
        _linhas.append({"local": _l, "wp_l(P)": str(_wp), "P_l ⇒ wp_l(P)": _s.check() == z3.unsat})
    mo.ui.table(_linhas, selection=None)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 2. Os dois sistemas de CHCs (R2)

    - **Orientado às pré-condições** (`chcspre`): $P_\ell(\mathsf X)$ é uma
      asserção sobre o estado **à entrada** de $\ell$, antes de $\mathsf T_\ell$.
      As cláusulas exprimem $P_\ell \Rightarrow \mathsf{wp}_\ell(P)$, uma por ramo:
      $P_\ell(\mathsf X)\wedge \mathsf T_\ell(\mathsf X,\mathsf X')\wedge \mathsf{sw}_{\ell,\ell'}(\mathsf X') \to P_{\ell'}(\mathsf X')$.
      Juntam-se $\mathit{Pre}\Rightarrow P_{system}$, $P_{stop}\Rightarrow \mathit{post}$ e
      $P_{error}\Rightarrow\bot$.
    - **Orientado às pós-condições** (`chcspost`): $Q_\ell(\mathsf X)$ é uma
      asserção sobre o estado **à saída** de $\ell$, depois de $\mathsf T_\ell$.
      As cláusulas exprimem $\mathsf{sp}_{\ell'}(Q_\ell\wedge\mathsf{sw}_{\ell,\ell'})\Rightarrow Q_{\ell'}$:
      $Q_\ell(\mathsf X)\wedge\mathsf{sw}_{\ell,\ell'}(\mathsf X)\wedge \mathsf T_{\ell'}(\mathsf X,\mathsf X')\to Q_{\ell'}(\mathsf X')$.
      A cláusula inicial é $\mathit{Pre}(\mathsf X)\wedge \mathsf T_{system}(\mathsf X,\mathsf X')\to Q_{system}(\mathsf X')$.
      Juntam-se $Q_{stop}\Rightarrow\mathit{post}$ e $Q_{error}\Rightarrow\bot$.

    Os dois sistemas são gerados a partir do mesmo objeto `CFA`. O parâmetro
    `com_post=False` retira a pós-condição, deixando só a segurança; usa-se na
    alínea 3.

    `spacer(chcs, timeout)` devolve `(sat, modelo)`, `(unsat, traço)` ou
    `(unknown, motivo)`. O contra-exemplo do caso `unsat` é obtido por
    *bounded model checking* sobre o mesmo CFA. Como o programa é determinista,
    o traço mais curto até `error` é o traço de execução.
    """)
    return


@app.cell
def _(time, z3):
    class CHCs:
        def __init__(self, cfa, preds, clausulas, nome):
            self.cfa, self.preds, self.clausulas, self.nome = cfa, preds, clausulas, nome


    def createpreds(cfa, letra):
        return {
            l: z3.Function(f"{letra}_{l}", *([cfa.sort] * len(cfa.VARS)), z3.BoolSort())
            for l in cfa.LOCAIS
        }


    def chcspre(cfa, com_post=True):
        """Sistema orientado às pré-condições: P_l é o estado à entrada de l (antes de T_l).
        Cada ramo exprime P_l => wp_l(P)."""
        P = createpreds(cfa, "P")
        X, Xp = cfa.vars(), cfa.vars("'")
        cl = [(cfa.pre(X), P["system"](*X))]
        for l, succ in cfa.branches().items():
            for lp, g in succ.items():
                # P_l(X) /\ T_l(X,X') /\ sw(X') => P_l'(X')
                cl.append((z3.And(P[l](*X), cfa.T(l, X, Xp), g(Xp)), P[lp](*Xp)))
        cl.append((P["stop"](*X), cfa.post(X) if com_post else z3.BoolVal(True)))
        cl.append((P["error"](*X), z3.BoolVal(False)))
        return CHCs(cfa, P, cl, "pre")


    def chcspost(cfa, com_post=True):
        """Sistema orientado às pós-condições: Q_l é o estado à saída de l (depois de T_l).
        Cada ramo exprime sp_l'(Q_l /\\ sw) => Q_l'."""
        Q = createpreds(cfa, "Q")
        X, Xp = cfa.vars(), cfa.vars("'")
        # Pre(X) /\ T_system(X,X') => Q_system(X')
        cl = [(z3.And(cfa.pre(X), cfa.T("system", X, Xp)), Q["system"](*Xp))]
        for l, succ in cfa.branches().items():
            for lp, g in succ.items():
                # Q_l(X) /\ sw(X) /\ T_l'(X,X') => Q_l'(X')
                cl.append((z3.And(Q[l](*X), g(X), cfa.T(lp, X, Xp)), Q[lp](*Xp)))
        cl.append((Q["stop"](*X), cfa.post(X) if com_post else z3.BoolVal(True)))
        cl.append((Q["error"](*X), z3.BoolVal(False)))
        return CHCs(cfa, Q, cl, "pos")


    def closeclause(chcs, corpo, cabeca):
        vs = chcs.cfa.vars() + chcs.cfa.vars("'")
        return z3.ForAll(vs, z3.Implies(corpo, cabeca))


    def spacer(chcs, timeout=30, bmc_fn=None):
        """Devolve (resultado, modelo|contra-exemplo|motivo, tempo)."""
        s = z3.SolverFor("HORN")
        s.set("engine", "spacer")
        s.set("timeout", int(timeout * 1000))
        for c, h in chcs.clausulas:
            s.add(closeclause(chcs, c, h))

        t0 = time.perf_counter()
        r = s.check()
        dt = time.perf_counter() - t0

        if r == z3.sat:
            m = s.model()
            X = chcs.cfa.vars()
            # sem model_completion: n, r, s, t têm de ficar livres na asserção
            modelo = {l: z3.simplify(m.eval(p(*X))) for l, p in chcs.preds.items()}
            return r, modelo, dt

        if r == z3.unsat:
            max_iter = int((2 ** (chcs.cfa.w / 2)) + 4)
            k_steps = 4 * max_iter + 8
            traco = bmc_fn(chcs.cfa, k_steps) if bmc_fn is not None else None
            return r, traco, dt

        return r, s.reason_unknown(), dt


    def abstractvars(e, X):
        """Troca as constantes n, r, s, t por Var(0..3) (formato esperado por substitute_funs)."""
        return z3.substitute(e, *[(x, z3.Var(i, x.sort())) for i, x in enumerate(X)])


    def validatemodel(chcs, modelo, timeout=60):
        """Substitui cada incógnita pelo modelo (fórmula sobre X = n, r, s, t) e verifica
        que cada cláusula é válida. Serve também para invariantes escritos à mão."""
        X0 = chcs.cfa.vars()
        subs = [(chcs.preds[l], abstractvars(modelo[l], X0)) for l in chcs.preds]
        res = []
        for corpo, cab in chcs.clausulas:
            f = z3.substitute_funs(z3.Implies(corpo, cab), *subs)
            s = z3.Solver()
            s.set("timeout", int(timeout * 1000))
            s.add(z3.Not(f))
            res.append(s.check() == z3.unsat)
        return res

    return CHCs, chcspost, chcspre, spacer, validatemodel


@app.cell
def _(z3):
    def bmc(cfa, kmax):
        """Procura o traço mais curto até error (o programa é determinista)."""
        L = {l: i for i, l in enumerate(cfa.LOCAIS)}
        s = z3.Solver()
        Xs = [cfa.vars(f"_0")]
        locs = [z3.Int("loc_0")]
        s.add(cfa.pre(Xs[0]), locs[0] == L["system"])
        for k in range(kmax):
            s.push()
            s.add(locs[k] == L["error"])
            if s.check() == z3.sat:
                m = s.model()
                tr = [(cfa.LOCAIS[m.eval(locs[i]).as_long()], [m.eval(x, True).as_long() for x in Xs[i]])
                      for i in range(k + 1)]
                return tr
            s.pop()
            X, Xn = Xs[k], cfa.vars(f"_{k+1}")
            ln = z3.Int(f"loc_{k+1}")
            passos = []
            for l, succ in cfa.branches().items():
                for lp, g in succ.items():
                    passos.append(z3.And(locs[k] == L[l], cfa.T(l, X, Xn), g(Xn), ln == L[lp]))
            s.add(z3.Or(passos))
            Xs.append(Xn); locs.append(ln)
        return None


    def validatetrace(cfa, traco):
        """O traço começa em system com a pré-condição, respeita T e as guardas e acaba em error."""
        if not traco or traco[0][0] != "system" or traco[-1][0] != "error":
            return False
        val = lambda v: cfa.const(v)
        if not z3.is_true(z3.simplify(cfa.pre([val(v) for v in traco[0][1]]))):
            return False
        for (l, x), (lp, xp) in zip(traco, traco[1:]):
            X, Xp = [val(v) for v in x], [val(v) for v in xp]
            if lp not in cfa.branches()[l]:
                return False
            if not z3.is_true(z3.simplify(z3.And(cfa.T(l, X, Xp), cfa.sw(l, lp, Xp)))):
                return False
        return True

    return (validatetrace,)


@app.cell
def _(mo):
    mo.md(r"""
    ### Experiências com o sistema completo (segurança + pós-condição)

    Corre os dois sistemas para $B=$ `bmax(w)`, em `BitVec` e em `Int`. Quando a
    resposta é `sat`, o modelo é validado cláusula a cláusula.
    """)
    return


@app.cell
def _(mo):
    TIMEOUT = 20
    mo.md(f'Limite de tempo por chamada ao Spacer: **{TIMEOUT} s**')
    return (TIMEOUT,)


@app.cell
def _(CFA, TIMEOUT, bmax, chcspost, chcspre, mo, spacer, validatemodel, z3):
    _linhas = []
    for _tipo, _ws in [("BitVec", [4, 6]), ("Int", [4, 6, 8])]:
        for _w in _ws:
            for _f in [chcspre, chcspost]:
                _cfa = CFA(_w, bmax(_w), _tipo)
                _ch = _f(_cfa)
                _r, _m, _dt = spacer(_ch, TIMEOUT)
                _v = all(validatemodel(_ch, _m)) if _r == z3.sat else "—"
                _linhas.append({"tipo": _tipo, "w": _w, "sistema": _ch.nome, "resultado": str(_r),
                                "tempo (s)": round(_dt, 2), "modelo válido": _v})
    mo.ui.table(_linhas, selection=None)
    return


@app.cell
def _(mo):
    mo.md(r"""
    **Limites observados** (z3 5.5, nos testes; os tempos podem variar):

        - `BitVec` com pós-condição: `sat` só para $w=4$. Para $w\ge 6$, ambos os
          sistemas esgotam o tempo (foi testado até 30 s). O invariante necessário,
          $s=(r+1)^2$, é não-linear, e o Spacer generaliza mal sobre vetores de bits
          com multiplicação.
        - `Int` com pós-condição: resolve $w=4,6$ em poucos segundos, mas o tempo
      varia entre execuções (numa corrida, o sistema pós com $w=6$ esgotou 30 s).
      Para $w\ge 8$, ambos os sistemas dão `unknown`. A causa é a pós-condição
      não-linear $r^2\le n<(r+1)^2$: o Spacer usa aritmética linear para
      generalizar e acaba por esgotar o tempo.
    - Sem a pós-condição (só segurança, alínea 3), o problema fica linear em
          `Int` e escala `muito melhor`.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 3. Limite de segurança (R3)

    **Dedução.** Seja $m = 2^{w/2}$, de modo que $2^w-1 = m^2-1$. Pelo invariante,
    uma iteração que parte de $r$ só acontece se $s=(r+1)^2\le n$ e calcula
    $s+t=(r+2)^2$. Há "overflow" se e só se existe $r\ge0$ com
    $(r+1)^2\le n$ e $(r+2)^2 \ge m^2$, isto é, $r \ge m-2$. Como $(r+1)^2$
    cresce com $r$, isto equivale a $(m-1)^2 \le n$. O menor $n$ que dá erro é,
    portanto, $(m-1)^2$, e os inputs seguros são exatamente $0\le n<(m-1)^2$:

    $$B_{max}(w) = \big(2^{w/2}-1\big)^2 = 2^w - 2^{w/2+1} + 1.$$

    As outras somas não dão problemas: no ciclo, $r\le m-2$ e $t\le 2m-1$.
    Com $B = B_{max}+1$, o input $n=(m-1)^2$ é admitido e produz "overflow".
    """)
    return


@app.cell
def _():
    def runprogram(n, w):
        MAX = 2**w - 1
        r, s, t = 0, 1, 1
        while s <= n:
            r, t = r + 1, t + 2
            if s + t > MAX:
                return None  # overflow
            s = s + t
        return r


    def bmax(w):
        return (2 ** (w // 2) - 1) ** 2

    return bmax, runprogram


@app.cell
def _(bmax, math, mo, runprogram):
    _linhas = []
    for _w in range(2, 13, 2):
        _ok, _primeiro = True, None
        for _n in range(2 ** _w):
            _r = runprogram(_n, _w)
            if _r is None:
                _primeiro = _n if _primeiro is None else _primeiro
            elif _r != math.isqrt(_n):
                _ok = False
        _linhas.append({"w": _w, "isqrt correto": _ok, "1º n com overflow": _primeiro,
                        "bmax(w)": bmax(_w), "coincide": _primeiro == bmax(_w)})
    assert all(_x["isqrt correto"] and _x["coincide"] for _x in _linhas)
    mo.vstack([mo.md("**Validação por execução direta** ($0\\le n<2^w$)"), mo.ui.table(_linhas, selection=None)])
    return


@app.cell
def _(mo):
    mo.md(r"""
    ### Provas com o Spacer (só segurança, `com_post=False`)

    Para cada $w$: com $B=B_{max}(w)$ espera-se `sat`, e o modelo é validado;
    com $B+1$ espera-se `unsat`, e o traço até `error` é validado contra o CFA.
    """)
    return


@app.cell
def _(
    CFA,
    TIMEOUT,
    bmax,
    chcspost,
    chcspre,
    mo,
    spacer,
    validatemodel,
    validatetrace,
    z3,
):
    _linhas, tracos = [], {}
    for _tipo, _ws in [("BitVec", [4, 6]), ("Int", [4, 6, 8, 10])]:
        for _w in _ws:
            for _B in [bmax(_w), bmax(_w) + 1]:
                for _f in [chcspre, chcspost]:
                    _cfa = CFA(_w, _B, _tipo)
                    _ch = _f(_cfa, com_post=False)
                    _r, _m, _dt = spacer(_ch, TIMEOUT)
                    if _r == z3.sat:
                        _v = all(validatemodel(_ch, _m))
                    elif _r == z3.unsat:
                        _v = validatetrace(_cfa, _m)
                        tracos[(_tipo, _w)] = _m
                    else:
                        _v = "—"
                    _linhas.append({"tipo": _tipo, "w": _w, "B": _B, "sistema": _ch.nome, "resultado": str(_r),
                                    "esperado": "sat" if _B == bmax(_w) else "unsat",
                                    "tempo (s)": round(_dt, 2), "modelo/traço válido": _v})
    mo.ui.table(_linhas, selection=None)
    return (tracos,)


@app.cell
def _(mo, tracos):
    _tr = tracos.get(("Int", 4))
    mo.vstack([
        mo.md("**Traço até `error`** ($w=4$, $B=10$; estados `(n, r, s, t)`)"),
        mo.ui.table([{"passo": _i, "local": _l, "n": _x[0], "r": _x[1], "s": _x[2], "t": _x[3]}
                     for _i, (_l, _x) in enumerate(_tr or [])], selection=None),
    ])
    return


@app.cell
def _(CFA, TIMEOUT, bmax, chcspre, mo, spacer, z3):
    _cfa = CFA(6, bmax(6), "Int")
    _r, _m, _ = spacer(chcspre(_cfa, com_post=False), TIMEOUT)
    mo.md("**Modelo do Spacer** (sistema pré, `Int`, $w=6$, só segurança)\n\n" +
          ("\n".join(f"- `{l}`: `{z3.simplify(f)}`" for l, f in _m.items()) if _r == z3.sat else str(_r)))
    return


@app.cell
def _(mo):
    mo.md(r"""
    ### Outra técnica: invariante indutivo escrito à mão (escala até $w=64$)

    O invariante abaixo é uma interpretação candidata das incógnitas $P_\ell$
    do sistema pré, com a pós-condição incluída. `validatemodel` verifica que,
    depois da substituição, todas as cláusulas são válidas. Isto prova a
    segurança e a correção parcial para $B=B_{max}(w)$. Pelo Capítulo 4, uma
    solução do sistema de CHCs garante que `error` é inacessível.

    Nos testes, em `Int` a verificação demora segundos até $w=64$. Em
    `BitVec`, $w=16$ é rápido, $w=32$ demorou ~2 min, e $w=64$ esgota o tempo
    nas cláusulas com multiplicação: o "bit-blasting" de um multiplicador de 130
    bits é o fator limitante.
    """)
    return


@app.cell
def _(z3):
    def manualinvariant(cfa):
        """Interpretação das incógnitas P_l do sistema pré, escrita à mão."""
        X = cfa.vars()
        n, r, s, t = X
        k, le, lt = cfa.const, cfa.le, cfa.lt
        base = z3.And(le(k(0), n), lt(n, k(cfa.B)), le(k(0), r), le(r, k(2 ** (cfa.w // 2))))
        loop = z3.And(base, t == 2 * r + 1, s == (r + 1) * (r + 1), le(r * r, n))
        return {
            "system": cfa.pre(X),
            "loop": loop,
            "body": z3.And(loop, le(s, n)),
            "add": z3.And(base, le(k(1), r), t == 2 * r + 1, s == r * r, le(s, n)),
            "stop": cfa.post(X),
            "error": z3.BoolVal(False),
        }

    return (manualinvariant,)


@app.cell
def _(CFA, bmax, chcspre, manualinvariant, mo, time, validatemodel):
    _linhas = []
    for _tipo, _ws in [("Int", [8, 16, 32, 64]), ("BitVec", [8, 16])]:
        for _w in _ws:
            _cfa = CFA(_w, bmax(_w), _tipo)
            _t0 = time.time()
            _v = validatemodel(chcspre(_cfa), manualinvariant(_cfa), timeout=60)
            _linhas.append({"tipo": _tipo, "w": _w, "B": bmax(_w), "todas as cláusulas válidas": all(_v),
                            "tempo (s)": round(time.time() - _t0, 2)})
    mo.ui.table(_linhas, selection=None)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 4. Terminação (R4)

    **Função de "ranking".** No local `loop`: $\rho(\mathsf X) = n - s + 1$.

    Provo, para todo o estado $(\mathsf X)$ **acessível** de `loop` em que a guarda $s\le n$ é
    verdadeira, que:

    1. $\rho(\mathsf X)\ge 0$;
    2. $\rho(\mathsf X') < \rho(\mathsf X)$, sendo $\mathsf X'$ o estado de volta a
       `loop` depois de `body` e `add` (sem "overflow").

    A codificação é em CHCs: ao sistema pré (só segurança) juntam-se duas
    cláusulas-consulta sobre $P_{loop}$. Se o Spacer encontra um modelo,
    $P_{loop}$ é um invariante que implica as duas condições. Nesta função, a
    segunda condição precisa de $t\ge 0$, ou seja, de um invariante, e não só da
    guarda. Em `BitVec`, onde o Spacer não escala, é reaproveitado o invariante
    escrito à mão da alínea 3 e verificam-se as duas condições diretamente com SMT.

    **Por que razão isto garante a terminação.** $\rho$ toma valores inteiros.
    Enquanto o ciclo continua, $\rho \ge 0$, e cada iteração diminui $\rho$ pelo
    menos 1. Como não há sequências infinitas estritamente decrescentes em
    $\mathbb N$, o ciclo faz no máximo $\rho(\mathsf X_0)=n$ iterações. Fora do
    ciclo, o CFA não tem outros ciclos, e `stop` e `error` são terminais.
    Portanto, toda a execução termina, em `stop` ou em `error`. Para
    $B\le B_{max}$, a alínea 3 garante que termina em `stop`.
    """)
    return


@app.cell
def _(CHCs, chcspre, z3):
    def rho(cfa, X):
        n, r, s, t = X
        return n - s + 1


    def chcstermination(cfa):
        """Sistema pré + duas cláusulas-consulta no local loop com a guarda verdadeira."""
        base = chcspre(cfa, com_post=False)
        P = base.preds
        X, Xp = cfa.vars(), cfa.vars("'")
        n, r, s, t = X
        guarda = cfa.le(s, n)
        # uma iteração completa: body ; add  (sem overflow)
        Xb = cfa.command("body", X)
        it = z3.And(z3.Not(cfa.overflow(Xb)), cfa.T("add", Xb, Xp))
        if cfa.tipo == "BitVec":  # comparações com sinal: os valores são < 2^(w+1) << 2^(W-1)
            ge0 = rho(cfa, X) >= 0
            dec = rho(cfa, Xp) < rho(cfa, X)
        else:
            ge0 = rho(cfa, X) >= 0
            dec = rho(cfa, Xp) < rho(cfa, X)
        cl = list(base.clausulas)
        cl.append((z3.And(P["loop"](*X), guarda), ge0))
        cl.append((z3.And(P["loop"](*X), guarda, it), dec))
        return CHCs(cfa, P, cl, "terminacao")

    return chcstermination, rho


@app.cell
def _(
    CFA,
    TIMEOUT,
    bmax,
    chcstermination,
    manualinvariant,
    mo,
    rho,
    spacer,
    validatemodel,
    z3,
):
    def checkranking(cfa, inv_loop):
        X, Xp = cfa.vars(), cfa.vars("'")
        n, r, s, t = X
        g = cfa.le(s, n)
        Xb = cfa.command("body", X)
        it = z3.And(z3.Not(cfa.overflow(Xb)), cfa.T("add", Xb, Xp))
        res = []
        for f in [z3.Implies(z3.And(inv_loop, g), rho(cfa, X) >= 0),
                  z3.Implies(z3.And(inv_loop, g, it), rho(cfa, Xp) < rho(cfa, X))]:
            s_ = z3.Solver(); s_.add(z3.Not(f)); res.append(s_.check() == z3.unsat)
        return all(res)

    _linhas = []
    for _w in [4, 6, 8, 10]:
        _cfa = CFA(_w, bmax(_w), "Int")
        _ch = chcstermination(_cfa)
        _r, _m, _dt = spacer(_ch, TIMEOUT)
        _linhas.append({"técnica": "CHC + Spacer", "tipo": "Int", "w": _w, "resultado": str(_r),
                        "verificado": all(validatemodel(_ch, _m)) if _r == z3.sat else "—", "tempo (s)": round(_dt, 2)})
    for _tipo, _ws in [("BitVec", [4, 8, 16]), ("Int", [32, 64])]:
        for _w in _ws:
            _cfa = CFA(_w, bmax(_w), _tipo)
            _linhas.append({"técnica": "invariante manual + SMT", "tipo": _tipo, "w": _w, "resultado": "—",
                            "verificado": checkranking(_cfa, manualinvariant(_cfa)["loop"]), "tempo (s)": "—"})
    mo.ui.table(_linhas, selection=None)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Notas finais

    - **Correspondência de nomes.** `CFA` (R1), `CFA.wp` (o `wp(l, Q)` pedido),
      `chcspre`, `chcspost`, `spacer`, `validatemodel`, `bmc`, `validatetrace`,
      `bmax`, `runprogram`, `rho`, `chcstermination`, `checkranking`.
    - Em `BitVec`, as comparações de $\rho$ usam ordem com sinal (`<`, `>=` do
      z3py). É seguro porque todos os valores são $<2^{w+1}\ll 2^{W-1}$; as
      guardas do programa usam ordem sem sinal (`ULE`/`ULT`).
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ##Utilização de LLM's

    - Foi utilizado o Gemini como auxílio na resolução do trabalho prático.
    - https://share.gemini.google/fzBEQPXuooiq
    """)
    return


if __name__ == "__main__":
    app.run()
