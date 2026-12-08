# 动态速率 §2.13 的冻结路径、局部质量和 Hessian 可积性

动态速率修订稿的 13 个既定标签中，完整通过 11 个（84.62%）。尚待验收的是任意固定阶的有限剖面 `thm:finite-profile-stage3` 和动态选速 Type II 爆破主定理 `thm:main`。本次核验给出了限制两种构造路线的必要条件。其中一项直接检验 §2.13 的实际 Hartree 线性化。已验收的十一项依据修订稿的既有严格记录。

## 同一物理剖面的固定测试

取早稿允许的输入 $h=g=0$、终端调制参数 $(\mu_\infty,\vartheta_\infty)=(3/4,0)$。可取常相位为零。这给出 $b=2/(3s)$、$\omega=0$、$\zeta_s=0$，以及 $\ell=\lambda^{-1}\to0$。下述分析适用于在固定正环带上满足所列时空正则性的候选剖面 $U$。为简洁起见，记 $q(F)=((r\Re F)',(r\Im F)')$，各分量采取正半轴上的 $L^2$ 范数。终端固定代数项 $\eta$ 可取任意复径向能量数据，允许非零。

若 $U$ 的终端能量分解趋于 $W+\ell^{1/2}\eta(\ell\,\cdot)$，且真实残差 $\mathcal F_b(U)=iU_s+\Delta U+N(U)+ib\Lambda U$ 的径向能量范数为 $O(s^{-p})$、$p>1$，则在一个固定实光滑检验 $f=W\chi_0$ 上，真实线性化差 $G_s=(DN(U(s))-DN(W))f$ 的径向能量范数不能在任何终端时间半线上可积。这里 $\chi_0$ 是项目原有的 `thresholdBump`，其支集在 $[1/4,3/4]$ 内。对同一有界实线性算子 $H_s$ 的实现，也排除了 $\|H_s\|$ 在终端半线上的可积性。此前以单点相位展开证明的阻碍需要预设首个非零相位系数。本次由方程与终端能量分解推得结论。

- 能量分解在变量 $q$ 上的伸缩是 $q(r)\mapsto\sqrt\ell\,q(\ell r)$。它保持半线 $L^2$ 范数。固定数据在 $[0,2\ell]$ 上的局部能量趋零，遂得 $U\to W$ 在 $1\le r\le2$ 一致成立，且局部径向梯度的平方积分有界。
- 在这个环带，输入 $f(r)=0$。真实线性化输出因此是 $U(r)$ 的实数倍，参考输出在整个环带有正下界。两个二维向量取行列式，即得 $c|\Im U(s,r)|\le |U(s,r)|\,|G_s(r)|$，其中 $c>0$ 与 $s,r$ 无关。径向能量的点值界由原函数积分和 Cauchy–Schwarz 给出。
- 取 $J=[5/4,7/4]$、$w(r)=r^2(r-5/4)^2(7/4-r)^2$，定义 $M(s)=\int_J w|U|^2$。按原方程计算质量恒等式时，Hartree 势乘 $U$ 的项完全消去。分部积分后，局部质量流的误差由 $\sup_{[1,2]}|\Im U|$ 与已控的局部能量控制。泡的尺度项为
  $$
  D_W=-\int_J r w'(r)W(r)^2\,dr
      =\int_J w(r)\frac{1-r^2}{(1+r^2)^2}\,dr<0.
  $$
  若 $a(s)$ 是虚部在环带上的可积上界，则对充分大的 $s$ 有 $M'(s)\ge (-D_W/6)/s-Ka(s)$。由终端匹配，$M(s)\to\int_J wW^2$。积分比较与 $\log s\to\infty$ 给出矛盾。该论证允许可积上界有时间尖峰。

一般形式在晚时正半线上要求 $U,\partial_s U$ 在与 $[1,2]$ 的乘积上连续，并要求实际径向导数及二阶径向导数在该环带具备证明积分恒等式所需的正则性。能量坐标通过积分原函数与实际剖面、实际残差、实际线性化在固定测试上的输出一致。另一个直接使用物理函数的版本对 $U,\mathcal F_b(U),G_s$ 的实虚分量显式要求空间 $C^1$ 与 $q\in L^2$，从函数本身生成全部坐标、迹及它们的等式。三个独立场的相容性无需作为输入。正则性较低的弱解若要援引此结论，仍须证明相应质量恒等式或适用这些正则性前提。

## 与原稿标签的对应

11 月 1 日 TeX 的 SHA-256 为 `db27c28acb08bcaa939869a53b911e0c55e4ba3dc93a5723bd70192e7207a81c`。其中第 2559–2601 行的慢 Hessian 由 $A_g,\overline{A_g},c_g$ 的辐射单项式组成。在上述输入上正次数项全部为零，若包含零次项，则它沿常参数轨道为常数，原稿另给的衰减界迫使它也为零。第 2743–2768 行要求强残差与可积 Hessian 余项，第 2826–2842 行给出同一剖面的终端能量匹配。对满足上述物理表示与正则性的剖面，这组要求不能同时成立。在实 Hamilton Hessian 的约定下，共同的拉普拉斯项在作差时消去，线性化差的整体符号不影响范数。阻碍针对未扣除任何非可积慢项的线性化差。对一个重新定义的慢算子，需检验的量是扣除它后的余项。

11 月 2 日的公开验收记录把四区原方程消元、终端代数支及区域能量前提归入修订 §2.13。11 月 8 日的公开复述保留了 $\mathbb L_N=\mathbb L_0+\mathbb K_{\rm sl}+\mathbb R_{\rm int}$ 和余项时间可积的要求。完整修订 TeX（`HBL_DynamicTypeII_Revised11of13_CANDIDATE_20261102.tex`，登记 SHA-256 为 `b1cb0889b46896d53468e3bb0be494b03f14a454e1edbbd1bd51ea23c0357e73`）仍缺原件。特别需要该版 §2.13 对 $g$ 的量词和对 $\mathbb K_{\rm sl}$ 的定义。已验收的局部 §2.12 本身使用正终端矩条件。从这个局部结论无法推断修订 §2.13 是否包括 $g=0$。[修订范围](https://github.com/penghongzhong/HBL/blob/ef8c027de2485b9c4e166c97215743c4ef0c100d/verification/HBL_REVISED_212_STRICT_ACCEPTED_20261102.md) · [有限剖面结论的公开复述](https://github.com/penghongzhong/HBL/blob/ef8c027de2485b9c4e166c97215743c4ef0c100d/verification/HBL_213_GREEN_MOVING_TWO_CHANNEL_20261108.tex#L4416-L4432)

## 物理时间下的主定理

对径向能量有界且满足同一截断场精确弱局部质量恒等式的轨道，固定物理时间 $t<T$ 的截断质量幅度与终端值之差至多为 $2K(T-t)/R$。若终端只有集中泡及强趋零的能量误差，每个固定截断的终端质量都为零。令截断半径 $R$ 趋于无穷，较早时刻的任意固定小球上质量随之为零，与真实泡 $W$ 在其集中半径附近的下界矛盾。此结论允许变相位，无需假设初始总质量有限。它表明满足该质量恒等式的单泡轨道必须有非零的终端余项。原主定理容许非零终端辐射。相应强解的存在、同一解的调制参数以及动态选速仍待证明。


## 复验记录

固定源码提交为 [4605d1bc1ee8](https://github.com/penghongzhong/HBL/tree/4605d1bc1ee8fa0e29ec0f445ee7c1e926fd25d6)。各文件在下列成功运行中的内容与该提交逐一一致。终端源码以 Lean 4.35.0-rc3、Mathlib `a98628e16c11f5167f16124105ddce53efa9bfe5`、`--trust=0 -DwarningAsError=true` 核验。列入审计的每条声明的传递公理均为 `Classical.choice`、`Quot.sound`、`propext`。表中的声明均属于证明链，完整稿件通过数按原有 13 个标签计算。

| 核验内容 | 固定源码 | 严格运行 |
|---|---|---|
| 固定光滑输入在正环带上检测虚部 | [AnnularPhaseDetector](https://github.com/penghongzhong/HBL/blob/4605d1bc1ee8fa0e29ec0f445ee7c1e926fd25d6/HBL/TypeIIDynamicSelection/AnnularPhaseDetector.lean) | [48006501130](https://github.com/penghongzhong/HBL/actions/runs/48006501130) |
| 任意固定终端能量尾项的伸缩、迹和局部梯度 | [AnnularTerminalEnergy](https://github.com/penghongzhong/HBL/blob/4605d1bc1ee8fa0e29ec0f445ee7c1e926fd25d6/HBL/TypeIIDynamicSelection/AnnularTerminalEnergy.lean) | [48007865310](https://github.com/penghongzhong/HBL/actions/runs/48007865310) |
| 允许可积尖峰的对数漂移判据 | [IntegrableDriftObstruction](https://github.com/penghongzhong/HBL/blob/4605d1bc1ee8fa0e29ec0f445ee7c1e926fd25d6/HBL/TypeIIDynamicSelection/IntegrableDriftObstruction.lean) | [48008607691](https://github.com/penghongzhong/HBL/actions/runs/48008607691) |
| 平方截断的局部质量端点估计 | [TerminalMassRigidity](https://github.com/penghongzhong/HBL/blob/4605d1bc1ee8fa0e29ec0f445ee7c1e926fd25d6/HBL/TypeIIDynamicSelection/TerminalMassRigidity.lean) | [48006806291](https://github.com/penghongzhong/HBL/actions/runs/48006806291) |
| 原截断与实际集中泡排除零终端余项 | [PureBubbleMassExclusion](https://github.com/penghongzhong/HBL/blob/4605d1bc1ee8fa0e29ec0f445ee7c1e926fd25d6/HBL/TypeIIDynamicSelection/PureBubbleMassExclusion.lean) | [48008023117](https://github.com/penghongzhong/HBL/actions/runs/48008023117) |
| 晚时局部质量恒等式与可积虚部障碍 | [MassShellObstruction](https://github.com/penghongzhong/HBL/blob/4605d1bc1ee8fa0e29ec0f445ee7c1e926fd25d6/HBL/TypeIIDynamicSelection/MassShellObstruction.lean) | [48009011147](https://github.com/penghongzhong/HBL/actions/runs/48009011147) |
| 同一剖面、实际残差与单个固定 Hessian 测试 | [FrozenProfileIncompatibility](https://github.com/penghongzhong/HBL/blob/4605d1bc1ee8fa0e29ec0f445ee7c1e926fd25d6/HBL/TypeIIDynamicSelection/FrozenProfileIncompatibility.lean) | [48009011074](https://github.com/penghongzhong/HBL/actions/runs/48009011074) |
