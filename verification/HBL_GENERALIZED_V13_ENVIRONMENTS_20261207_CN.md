# 广义 Hartree blowup v13 候选稿｜原稿环境核验索引

- 原稿：`hartree_typeII_blowup_reduction_v13.tex`（310323 bytes，8767行；文件库版本1）。目前没有 Dot 独立交接的源码哈希或仓库提交，不能确认是其第二项目。
- 分母：按源文件顺序统计 theorem/lemma/proposition/corollary，共73项；不计 definition 或 remark，不以辅助定理代替原稿环境。
- 当前本会话证据口径：0/73 个完整环境已验收（不是断言历史其他环境无成果）；独立辅助18项已严格成功（CI 47677745137、47690133432、47701962404、47708006241）。第3项原文 rank one 必须更正，alpha=2 的高阶项恒零；没有统一截断界时，余项估计也需增加截断范数因子。第2项多极系数分类、递推、模界与逐项几何主控已严格通过；全阶 Euler 尾项已严格通过；真实归一化标量全级数仍在严格验证，尚缺真实角核与逐项求导回接。
- 本稿最终爆破结论保留原稿的条件性闭合假设；不将条件性归约等同无条件证明。

| 顺序号 | TeX行 | 原环境 | 当前审计 |
|---:|---:|---|---|
| 1 | 209 | `\begin{theorem}[Radial short-range reduction]\label{thm:radial-reduction}` | 待完整环境对照 |
| 2 | 278 | `\begin{theorem}[Separated-radii multipole expansion]\label{thm:multipole}` | 系数分类、递推、模界及任意阶 Euler 尾项已严格通过；整项未验收 |
| 3 | 317 | `\begin{corollary}[Finite-rank expansion between separated cutoffs]\label{cor:cutoff-multipole}` | 原陈述有反例；整项未验收 |
| 4 | 339 | `\begin{proposition}[Exact Hilbert--Schmidt threshold]\label{prop:HS-threshold}` | 待完整环境对照 |
| 5 | 364 | `\begin{theorem}[Morse index and threshold channels]\label{thm:morse}` | 待完整环境对照 |
| 6 | 387 | `\begin{proposition}[Exact phase threshold basis and moment obstruction]\label{prop:phase-basis}` | 待完整环境对照 |
| 7 | 424 | `\begin{theorem}[Meromorphic resolvents away from threshold]\label{thm:fredholm}` | 待完整环境对照 |
| 8 | 462 | `\begin{theorem}[Explicit rank-one zero-energy resolvent law]\label{thm:threshold-resolvent}` | 待完整环境对照 |
| 9 | 500 | `\begin{theorem}[H\"older threshold remainder and spectral differentiation]` | 待完整环境对照 |
| 10 | 560 | `\begin{theorem}[Explicit crossed Hamiltonian threshold law]` | 待完整环境对照 |
| 11 | 623 | `\begin{theorem}[Exact threshold forcing]\label{thm:renormalized}` | 待完整环境对照 |
| 12 | 660 | `\begin{theorem}[Explicit first phase correction]\label{thm:phase-correction}` | 待完整环境对照 |
| 13 | 694 | `\begin{theorem}[Asymptotic rigidity of the first real correction]\label{thm:real-tail}` | 待完整环境对照 |
| 14 | 762 | `\begin{theorem}[Affine-tail Fredholm normalization and global first real correction]` | 待完整环境对照 |
| 15 | 885 | `\begin{proposition}[Quantitative and cutoff-invariant affine normalization]` | 待完整环境对照 |
| 16 | 901 | `\begin{theorem}[Exact two-channel zero-energy normalization]` | 待完整环境对照 |
| 17 | 961 | `\begin{theorem}[Exact matrix threshold spaces]\label{thm:matrix-threshold}` | 待完整环境对照 |
| 18 | 999 | `\begin{theorem}[Self-similar Frobenius basis and first matching identity]` | 待完整环境对照 |
| 19 | 1105 | `\begin{theorem}[Dyadic near-diagonal polyhomogeneous expansion]\label{thm:dyadic-near-diagonal}` | 待完整环境对照 |
| 20 | 1142 | `\begin{proposition}[Scaling-commutator closure]\label{prop:scaling-commutator}` | 待完整环境对照 |
| 21 | 1200 | `\begin{theorem}[Moving-cutoff commutator calculus]\label{thm:moving-cutoff-calculus}` | 待完整环境对照 |
| 22 | 1286 | `\begin{proposition}[Sharp monopole asymptotic of the moving-cutoff leakage]\label{prop:sharp-moving-HS}` | 待完整环境对照 |
| 23 | 1320 | `\begin{corollary}[Conservation of the threshold coordinate under moving cutoffs]\label{cor:moving-cutoff-threshold-charge}` | 待完整环境对照 |
| 24 | 1343 | `\begin{theorem}[Exact Riesz--Mellin power--log calculus]\label{thm:riesz-mellin}` | 待完整环境对照 |
| 25 | 1401 | `\begin{theorem}[Fractional Frobenius inversion]\label{thm:fractional-frobenius}` | 待完整环境对照 |
| 26 | 1451 | `\begin{proposition}[Formal exponent--log closure]\label{prop:exponent-log-closure}` | 待完整环境对照 |
| 27 | 1494 | `\begin{theorem}[Audited conditional closure]\label{thm:conditional}` | 待完整环境对照 |
| 28 | 1527 | `\begin{theorem}[Minimal audited closure criterion]\label{thm:main-smooth-intro}` | 待完整环境对照 |
| 29 | 1612 | `\begin{lemma}[Explicit angular kernel]\label{lem:angular}` | 待完整环境对照 |
| 30 | 1659 | `\begin{lemma}[Separated radii]\label{lem:separated}` | 待完整环境对照 |
| 31 | 1680 | `\begin{lemma}[Near-diagonal bounds]\label{lem:diagonal}` | 待完整环境对照 |
| 32 | 1708 | `\begin{proposition}[Compactness]\label{prop:compactness}` | 待完整环境对照 |
| 33 | 1785 | `\begin{lemma}[Ground-state transform]\label{lem:gst}` | 待完整环境对照 |
| 34 | 1817 | `\begin{lemma}[At most one negative direction]\label{lem:index-at-most-one}` | 待完整环境对照 |
| 35 | 1839 | `\begin{lemma}[A negative direction]\label{lem:negative}` | 待完整环境对照 |
| 36 | 1910 | `\begin{lemma}[Weighted short-range mapping]\label{lem:weighted-Q}` | 待完整环境对照 |
| 37 | 2022 | `\begin{lemma}[First free threshold expansion]\label{lem:free-threshold}` | 待完整环境对照 |
| 38 | 2079 | `\begin{lemma}[Rank-one Fredholm inversion]\label{lem:rank-one-Fredholm}` | 待完整环境对照 |
| 39 | 2261 | `\begin{lemma}[H\"older remainder for the free half-line resolvent]` | 待完整环境对照 |
| 40 | 2337 | `\begin{lemma}[H\"older rank-one Fredholm inversion]` | 待完整环境对照 |
| 41 | 2583 | `\begin{lemma}[Quantitative free Hamiltonian threshold expansion]` | 待完整环境对照 |
| 42 | 2644 | `\begin{lemma}[H\"older Fredholm inversion through a finite threshold block]` | 待完整环境对照 |
| 43 | 3195 | `\begin{lemma}[Integral tail on quadratic profiles]\label{lem:T-quadratic}` | 待完整环境对照 |
| 44 | 5543 | `\begin{proposition}[Arbitrary finite inner threshold inversion]\label{prop:finite-inner-inversion}` | 待完整环境对照 |
| 45 | 5746 | `\begin{proposition}[Outgoing power--log inversion]\label{prop:outgoing-selfsimilar-inversion}` | 待完整环境对照 |
| 46 | 5815 | `\begin{theorem}[Matched right inverse under $\mathrm{RE}_J$]\label{thm:matched-right-inverse}` | 待完整环境对照 |
| 47 | 6017 | `\begin{theorem}[Matched parametrix under the regional endpoint package]\label{thm:closed-matched-parametrix}` | 待完整环境对照 |
| 48 | 6175 | `\begin{proposition}[Energy-level graph norm]\label{prop:energy-graph-norm}` | 待完整环境对照 |
| 49 | 6370 | `\begin{theorem}[Polynomial exponential trichotomy under $\mathrm{PE}_2$]\label{thm:polynomial-trichotomy}` | 待完整环境对照 |
| 50 | 6563 | `\begin{lemma}[Reduction of the second-order nonlinear estimate]\label{lem:quadratic-graph-reduction}` | 待完整环境对照 |
| 51 | 6701 | `\begin{theorem}[Exact solution from the two closure packages]\label{thm:exact-typeII-closed}` | 待完整环境对照 |
| 52 | 6811 | `\begin{corollary}[Single-bubble concentration]\label{cor:single-bubble-concentration}` | 待完整环境对照 |
| 53 | 6853 | `\begin{lemma}[Critical dual estimate]\label{lem:critical-dual}` | 待完整环境对照 |
| 54 | 6890 | `\begin{proposition}[Quadratic Hartree remainder]\label{prop:quadratic-remainder}` | 待完整环境对照 |
| 55 | 6959 | `\begin{lemma}[Riesz estimates at two derivatives]\label{lem:Riesz-H2-smooth}` | 待完整环境对照 |
| 56 | 7095 | `\begin{theorem}[Differentiated Hartree estimate in the smooth range]` | 待完整环境对照 |
| 57 | 7295 | `\begin{proposition}[Center graph-domain reduction]` | 待完整环境对照 |
| 58 | 7386 | `\begin{lemma}[Concrete Kummer endpoint bound]\label{lem:Kummer-endpoint-bound}` | 待完整环境对照 |
| 59 | 7451 | `\begin{lemma}[Remote weighted Volterra inverse]\label{lem:remote-Volterra}` | 待完整环境对照 |
| 60 | 7521 | `\begin{theorem}[Conditional verification of the regional endpoint estimates]` | 待完整环境对照 |
| 61 | 7676 | `\begin{corollary}[Conditional physical second-order package]` | 待完整环境对照 |
| 62 | 7708 | `\begin{theorem}[Exact prescribed-rate blow-up under the audited closure hypotheses]` | 待完整环境对照 |
| 63 | 7850 | `\begin{lemma}[Low--high frequency embedding]\label{lem:Xsigma-Linfty}` | 待完整环境对照 |
| 64 | 7920 | `\begin{lemma}[Fractional second-order scalar remainder]` | 待完整环境对照 |
| 65 | 8025 | `\begin{theorem}[Fractional Hartree remainder for $\alpha>1/2$]` | 待完整环境对照 |
| 66 | 8100 | `\begin{corollary}[Fractional extension of the conditional theorem]` | 待完整环境对照 |
| 67 | 8186 | `\begin{lemma}[Remote-to-inner finite-moment expansion]\label{lem:v13-remote-inner}` | 待完整环境对照 |
| 68 | 8275 | `\begin{lemma}[Outgoing Kummer cutoff estimate]\label{lem:v13-Kummer-cutoff}` | 待完整环境对照 |
| 69 | 8371 | `\begin{theorem}[Finite-source parametrix reduction]\label{thm:v13-finite-source-parametrix}` | 待完整环境对照 |
| 70 | 8417 | `\begin{proposition}[Zero-amplitude smoothness obstruction]\label{prop:v13-nemytskii-obstruction}` | 待完整环境对照 |
| 71 | 8473 | `\begin{proposition}[Stable product bounds and core consistency]\label{thm:v13-dilation-evolution}` | 待完整环境对照 |
| 72 | 8539 | `\begin{theorem}[Minimal conditional closure]\label{thm:v13-unconditional}` | 待完整环境对照 |
| 73 | 8566 | `\begin{theorem}[Independent closure audit]\label{thm:v13-audit}` | 待完整环境对照 |
