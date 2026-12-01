\\ Released under Apache 2.0 license as described in the file LICENSE.
\\ SPDX-License-Identifier: Apache-2.0
\\
\\ Standalone PARI/GP verifier for the five finite tests (C1)-(C5) on primes 7 <= r < 10,000.
\\ Run from five-five-r/:
\\   gp -q programs/tests.gp

default(parisize, 256000000);

chi5(n) = kronecker(n, 5);

Bexact(n) = 5^(n - 1) * sum(a = 1, 5, chi5(a) * subst(bernpol(n), 'x, a / 5));

Evec(r) = {
  my(g = lift(znprimroot(r)), gi = lift(1 / Mod(g, r)), cc, U, I, W, P, E);
  cc = vector(5, rho, sum(k = 0, 4, k * chi5(rho - 1 + r * k)));
  U = vector(r - 1); I = vector(r - 1);
  my(pw = 1, Ij = 1, ij = 1);
  for (j = 0, r - 2,
    I[j + 1] = Ij;
    U[r - 1 - j] = (cc[pw % 5 + 1] * Ij) % r;
    pw = (pw * g) % r; Ij = (Ij * ij) % r; ij = (ij * gi) % r);
  W = vector(2 * r - 3);
  my(Gk = 1, gk2 = 1);
  for (k = 0, 2 * r - 4, W[k + 1] = Gk; Gk = (Gk * gk2) % r; gk2 = (gk2 * g) % r);
  P = lift((Mod(1, r) * Polrev(U)) * (Mod(1, r) * Polrev(W)));
  E = vector(r - 1, m1, (I[m1] * polcoef(P, r - 2 + m1 - 1)) % r);
  E
};

badB(r) = {
  my(E = Evec(r), L = List());
  forstep (n = 2, r - 1, 2, if (E[n] == 0, listput(L, n)));
  Vec(L)
};

Tsum(r, k, j) = lift(sum(i = 0, j, Mod(binomial(j, i), r) * Mod(4, r)^i / Mod(i + 1, r)^k));

DeltaClosed(r) = {
  my(g = (r - 1) / 2);
  lift(Mod(Tsum(r, 2, g - 1), r) * Tsum(r, 2, g - 2) - Mod(Tsum(r, 1, g - 1), r) * Tsum(r, 3, g - 2))
};

cvec(p, n) = vectorv(n, i, polcoef(p, i - 1));

Lmap(a, r, Mexp) = {
  my(b = lift(lift(a^Mexp)) - 1);
  Mod(cvec(b \ r, 4), r)
};

Ttest(r) = {
  my(N = r^2, f = znorder(Mod(r, 5)), Mexp = r^f - 1, z = 'z,
     Phi = Mod(1, N) * polcyclo(5, z), Phir = Mod(1, r) * polcyclo(5, z),
     el, elr, col, u, pts = List(), degen = 0, v0, w, K);
  el = (c -> Mod(Mod(1, N) * c, Phi));
  elr = (c -> Mod(Mod(1, r) * c, Phir));
  col = (c -> Mod(cvec(lift(lift(c)), 4), r));
  u = Lmap(el(1 + z), r, Mexp);
  for (t0 = 0, r - 1,
    if ((t0^5 + 1) % r == 0, next);
    v0 = Lmap(el(t0 + z), r, Mexp) - Lmap(el(t0 + 1), r, Mexp);
    w = col(1 / elr(t0 + 1) - 1 / elr(t0 + z));
    K = matker(Mat([w, u, v0]));
    if (#K == 0, next);
    if (#K >= 2, degen++; listput(pts, Str("(", t0, ",DEGENERATE)")); next);
    if (K[3, 1] == 0, next);
    my(s = lift(K[1, 1] / K[3, 1]), j = lift(-K[2, 1] / K[3, 1]));
    listput(pts, Str("(", t0, ",", s, ";", j, ")")));
  w = col(elr(1 - z));
  listput(pts, "(inf,0;0)");
  if (u != 0 && matrank(Mat([w, u])) < 2, degen++; listput(pts, "(inf,ALL)"));
  (#pts == 2 && degen == 0 && pts[1] == "(0,0;0)" && pts[2] == "(inf,0;0)")
};

{
  my(cov = List(), c1fail = List(), wief = List());
  forprime (r = 7, 97,
    my(E = Evec(r));
    forstep (n = 2, r - 1, 2,
      if (Mod(Bexact(n), r) != Mod(n, r) / 5 * E[n], error("Bernoulli self-test failed"))));
  forprime (r = 7, 10000,
    my(ok1 = Ttest(r), ok2 = (r % 5 == 2 || r % 5 == 3), wf = (Mod(2, r^2)^(r - 1) == 1),
       bad = badB(r), dc = DeltaClosed(r));
    if (!ok1, listput(c1fail, r));
    if (wf, listput(wief, r));
    if (ok1 && ok2 && !wf && #bad == 0 && dc != 0, listput(cov, r)));
  printf("Covered primes < 10000: %d\n", #cov);
  printf("  < 59  (%d): %s\n", #select(r -> r < 59, Vec(cov)), select(r -> r < 59, Vec(cov)));
  printf("  >= 59 (%d): first 8 = %s, last = %d\n",
         #select(r -> r >= 59, Vec(cov)), Vec(cov)[8..15], cov[#cov]);
  printf("  (C1) failures: %s\n", Vec(c1fail));
  printf("  (C3) Wieferich: %s\n", Vec(wief));
}
quit;
