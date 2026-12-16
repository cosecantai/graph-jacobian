# Produces the integer matrices used in Jac8/SmallJac.lean (graphs D and F) and Jac8/Remark.lean
# (the graph of Remark 8.2): an exact Smith normal form of the reduced Laplacian together with
# its transformation matrices.  Lean checks the identities these matrices satisfy; this script
# is not part of the proof.
import sys, itertools

def matmul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def ident(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]

def snf(A):
    """returns U, S, V, Ui with U*A*V = S diagonal (divisibility chain), U,V unimodular, Ui = U^{-1}."""
    n = len(A); A = [r[:] for r in A]
    U = ident(n); V = ident(n); Ui = ident(n)
    def rowop(i, j, q):  # row_i -= q*row_j
        for c in range(n): A[i][c] -= q*A[j][c]
        for c in range(n): U[i][c] -= q*U[j][c]
        for r in range(n): Ui[r][j] += q*Ui[r][i]
    def rowswap(i, j):
        A[i], A[j] = A[j], A[i]; U[i], U[j] = U[j], U[i]
        for r in range(n): Ui[r][i], Ui[r][j] = Ui[r][j], Ui[r][i]
    def rowneg(i):
        A[i] = [-x for x in A[i]]; U[i] = [-x for x in U[i]]
        for r in range(n): Ui[r][i] = -Ui[r][i]
    def colop(i, j, q):  # col_i -= q*col_j
        for r in range(n): A[r][i] -= q*A[r][j]
        for r in range(n): V[r][i] -= q*V[r][j]
    def colswap(i, j):
        for r in range(n): A[r][i], A[r][j] = A[r][j], A[r][i]
        for r in range(n): V[r][i], V[r][j] = V[r][j], V[r][i]
    for t in range(n):
        while True:
            # pivot: smallest nonzero abs in submatrix
            best = None
            for i in range(t, n):
                for j in range(t, n):
                    if A[i][j] != 0 and (best is None or abs(A[i][j]) < abs(A[best[0]][best[1]])):
                        best = (i, j)
            if best is None: break
            rowswap(t, best[0]); colswap(t, best[1])
            if A[t][t] < 0: rowneg(t)
            done = True
            for i in range(t+1, n):
                q = A[i][t] // A[t][t]
                if q: rowop(i, t, q)
                if A[i][t] != 0: done = False
            for j in range(t+1, n):
                q = A[t][j] // A[t][t]
                if q: colop(j, t, q)
                if A[t][j] != 0: done = False
            if not done: continue
            # divisibility
            bad = None
            for i in range(t+1, n):
                for j in range(t+1, n):
                    if A[i][j] % A[t][t] != 0: bad = (i, j)
            if bad is None: break
            rowop(t, bad[0], -1)  # row_t += row_bad
    return U, A, V, Ui

def cert(n, edges, name):
    adj = [[0]*n for _ in range(n)]
    for a, b in edges: adj[a][b] = adj[b][a] = 1
    L = [[(sum(adj[i]) if i == j else 0) - adj[i][j] for j in range(n)] for i in range(n)]
    L0 = [r[1:] for r in L[1:]]
    U, S, V, Ui = snf(L0)
    m = n-1
    assert matmul(matmul(U, L0), V) == S
    assert matmul(U, Ui) == ident(m)
    s = [S[i][i] for i in range(m)]
    assert all(S[i][j] == 0 for i in range(m) for j in range(m) if i != j)
    idx = [i for i in range(m) if s[i] != 1]
    idx.sort(key=lambda i: -s[i])
    d = [s[i] for i in idx]
    print(name, "invariants", s, "d", d)
    k = len(idx)
    R = [[0] + U[i] for i in idx]                       # k x n
    G = [[0]*k for _ in range(n)]                       # n x k
    Y = [[0]*k for _ in range(n)]
    for jj, i in enumerate(idx):
        for x in range(m):
            G[x+1][jj] = Ui[x][i]
            Y[x+1][jj] = V[x][i]
        G[0][jj] = -sum(G[x+1][jj] for x in range(m))
    # W' = V (I-P) U
    P = [[int(i == j and i not in idx) for j in range(m)] for i in range(m)]
    Wp = matmul(matmul(V, P), U)
    W = [[0]*n] + [[0] + r for r in Wp]
    # reduce entries: R rows mod d (keeping column 0 zero), no further cleanup
    for i in range(k):
        R[i] = [x % d[i] for x in R[i]]
        R[i] = [x - d[i] if x > d[i]//2 else x for x in R[i]]
    # after changing R mod d, W must be recomputed: solve L W = I - e0 1^T - G R
    # (I - e0 1^T - G R) restricted: L0 W' = I' - G' R'  -> W' = V S^{-1} U (I' - G'R')
    Gp = [r[:] for r in G[1:]]; Rp = [r[1:] for r in R]
    GR = matmul(Gp, Rp)
    T = [[int(i == j) - GR[i][j] for j in range(m)] for i in range(m)]
    UT = matmul(U, T)
    for i in range(m):
        for j in range(m):
            assert UT[i][j] % s[i] == 0, (i, j)
            UT[i][j] //= s[i]
    Wp = matmul(V, UT)
    W = [[0]*n] + [[0] + r for r in Wp]
    # checks
    LW = matmul(L, W); GRf = matmul(G, R); RL = matmul(R, L); RG = matmul(R, G); LY = matmul(L, Y)
    for x in range(n):
        for y in range(n):
            assert LW[x][y] + GRf[x][y] + int(x == 0) == int(x == y)
    for i in range(k):
        for y in range(n): assert RL[i][y] % d[i] == 0
        for j in range(k): assert (RG[i][j] - int(i == j)) % d[i] == 0
    for x in range(n):
        for j in range(k): assert LY[x][j] == G[x][j]*d[j]
    for j in range(k): assert sum(G[x][j] for x in range(n)) == 0
    def lean(Mx):
        return "!![" + ";\n    ".join(", ".join(str(v) for v in r) for r in Mx) + "]"
    print(f"def R{name} : Matrix (Fin {k}) (Fin {n}) ℤ :=\n  {lean(R)}\n")
    print(f"def G{name} : Matrix (Fin {n}) (Fin {k}) ℤ :=\n  {lean(G)}\n")
    print(f"def Y{name} : Matrix (Fin {n}) (Fin {k}) ℤ :=\n  {lean(Y)}\n")
    print(f"def W{name} : Matrix (Fin {n}) (Fin {n}) ℤ :=\n  {lean(W)}\n")
    print("max entry", max(abs(v) for Mx in (R, G, Y, W) for r in Mx for v in r))

edgesD = [(0, 4), (4, 1), (0, 5), (5, 2), (0, 6), (6, 3), (1, 7), (7, 2), (1, 8), (8, 3), (2, 9), (9, 3)]
edgesF = [(0, 4), (4, 5), (5, 1), (2, 6), (6, 7), (7, 3), (0, 2), (0, 3), (1, 2), (1, 3)]
edgesT = [(0, i) for i in range(2, 8)] + [(i, 1) for i in range(2, 8)] + [(0, 8), (8, 9), (9, 1)]
cert(10, edgesD, "D")
cert(8, edgesF, "F")
cert(10, edgesT, "T")
