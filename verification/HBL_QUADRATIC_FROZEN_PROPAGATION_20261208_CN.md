# 实际 Hartree 冻结线性化的阈值传播与终端积分

令 $W=(1+r^2)^{-1/2}$，$Z=\Lambda W=W/2+rW'$，$P(f)=\kappa_H |x|^{-2}*f$，$P(W^4)=3W^2$。考虑实径向能量空间 $E=(\dot H^1_{\rm rad}(\mathbb R^3))^2$ 上的冻结生成元
$$
 A(u,v)=(L_-v,-L_+u),\quad
 D=L_-=-\Delta-3W^4,\quad L_+=-\Delta-9W^4-4W^3P(W^3\,\cdot).
$$
记 $Q$ 为 $\operatorname{diag}(L_+,D)$ 的实对称双线性型，$K_0=\operatorname{span}\{(Z,0),(0,W)\}$。

**冻结传播定理。** 存在 $e>0$ 以及 $AY_\pm=\pm eY_\pm$ 的实径向非零特征向量。取 $Y=\operatorname{span}(Y_+,Y_-)$，$E_* =\{z\in E:Q(z,Y_+)=Q(z,Y_-)=0\}$。这是包含 $K_0$ 的闭不变子空间，且 $E=Y\oplus E_*$。在所有实时间，
$$
 \|e^{tA}z\|_E\le C(1+|t|)^{1/4}\|z\|_E\qquad(z\in E_*).
$$
进而，对 $s\ge1$，任意 Bochner 强可测的 $F(s)\in E_*$，若 $\|F(s)\|_E\le C_Fs^{-p},\ p>5/4$，则
$$
 w(s)=-\int_s^\infty e^{(s-\sigma)A}F(\sigma)\,d\sigma,qquad
 \|w(s)\|_E\le C_p C_Fs^{5/4-p}.
$$
这是 $w'=Aw+F$ 的终端温和解。特别地 $p=4/3$ 给 $O(s^{-1/12})$。

**同一方程的谱输入。** Li、Liu、Tang、Xu，*Dynamics of radial threshold solutions for generalized energy-critical Hartree equation*，arXiv:2310.14646v2，式 (1.1) 中取 $N=3,\lambda=2,p=4$。核前常数的不同通过泡的常幅度重标消去；固定泡尺度的不同由空间伸缩共轭消去。原文在线性扰动方程左边放置线性化，若其生成元与本文符号相反，交换两个实特征值的标记即可。命题 2.14(a) 给出 Schwartz 径向双曲对，2.14(b) 给出同时满足 $Q(Y_\pm,h)=0$ 及与两个阈值模在 $E$ 中正交时的强制性。注 2.16 给出 Hamilton 反对称性、双曲向量自配对为零和两阈值模属于 $Q$ 的核；推论 2.17 给出交叉配对 $Q(Y_+,Y_-)\ne0$。其二次型与本文只差固定正倍数。同一原稿 a=1v16 命题 3.11（标签 thm:morse，第 1572 行起）亦识别这两个阈值模及径向 Morse 指数。[原论文第二节](https://arxiv.org/html/2310.14646v2#S2.SS6)

**有界时间演化。** 自由生成元 $J(-\Delta)$ 在 $E$ 上生成酉群，域为每个分量都属于 $\dot H^1\cap\dot H^3$。势扰动在 $E$ 有界。乘法 $W^4$ 的导数由 $\nabla W^4\in L^3$、$u\in L^6$ 处理。非局部项中 $g=W^3u\in L^{3/2}\cap L^2$；由 HLS，$P(g)\in L^3$，而 $\nabla P(g)\in L^2$ 由 Riesz 变换在 $L^2$ 的有界性。再用 $\nabla W^3\in L^6$、$W^3\in L^\infty$ 得所需梯度界。故有唯一强连续群，在每个有界时间区间上一致有界。群保 $Q$：先对生成元域中数据微分，$Q(Az,z)=0$ 来自 Hamilton 反对称性，再由稠密性推广。对于齐次空间中的域元素，此处 $Lz\in L^2$ 可由 $\dot H^1\cap\dot H^3\subset\dot H^2$、局部乘法及上述 HLS 界直接检验，故配对合法。

**双曲子空间与两条阈值模。** 因 $Q(Y_\pm,Y_\pm)=0$ 且 $Q(Y_+,Y_-)\ne0$，$Q|_Y$ 非退化，故两个配对坐标给出 $E=Y\oplus E_*$ 的连续投影。由 $Q$ 守恒和 $e^{tA}Y_\pm=e^{\pm et}Y_\pm$，$E_*$ 在正负时间均不变。由 $Q(K_0,E)=0$，$E_*$ 含 $K_0$。对任意 $h\in E_*$，令 $\eta=h-\Pi_{K_0}h$（能量 Hilbert 内积的正交投影）。则 $\eta$ 满足文献命题 2.14(b) 的全部四个正交条件，所以
$$
 Q(h,h)=Q(\eta,\eta)\ge c\|\eta\|_E^2
       =c\operatorname{dist}_E(h,K_0)^2 .
$$
对 $e^{tA}z_0$ 每个时刻用 $E$-正交投影分解
$$
 z(t)=(a(t)Z,d(t)W)+\eta(t),\qquad
 \|\eta(t)\|_E\le C\|z_0\|_E.
$$
这里仅由守恒与距离界控制 $\eta$；该正交投影无需与演化交换。

**用半径可选的截断配对控制两个阈值系数。** 取非负径向 $\chi$ 在 $[0,1]$ 等于一、在 $[2,\infty)$ 等于零；写 $\chi_R=\chi(r/R)$ 并定义
$$
   m_R=R^{-1}\int\chi_R WZ\,dx,\qquad
   T_Rz=R^{-1}\left(\int u\chi_RW\,dx,\int v\chi_R Z\,dx\right).
$$
由 $r^2WZ\to-1/2$ 及支配收敛，$m_R\to-2\pi\int_0^2\chi(\rho)d\rho\ne0$。因此 $R\ge R_0$ 时 $|m_R|\ge c_0$。由于 $\|\chi_RW\|_{6/5}+\|\chi_RZ\|_{6/5}=O(R^{3/2})$，有 $|T_R h|\le C R^{1/2}\|h\|_E$。对阈值分量恰有 $T_R(aZ,dW)=m_R(a,d)$。

两个截断椭圆残差满足
$$
 \|D(\chi_RW)\|_{6/5}+\|L_+(\chi_RZ)\|_{6/5}\le C R^{-1/2}.
$$
其中局部拉普拉斯交换子在 $R\le r\le2R$ 上量级 $O(R^{-3})$，其 $L^{6/5}$ 范数为 $O(R^{-1/2})$。乘法势与截断交换。实通道非局部交换子可分成常数倍的 $W^3P((1-\chi_R)W^3Z)$ 和 $(1-\chi_R)W^3P(W^3Z)$。第一项由 HLS、$\|W^3\|_2<\infty$、$\|(1-\chi_R)W^3Z\|_{3/2}=O(R^{-2})$ 得 $O(R^{-2})$。第二项用 $P(W^3Z)\in L^3$ 与 $\|(1-\chi_R)W^3\|_2=O(R^{-3/2})$。

对生成元域中的数据，$\partial_t T_Rz=R^{-1}(\langle v,D(\chi_RW)\rangle,-\langle u,L_+(\chi_RZ)\rangle)$。右侧两个配对中的阈值分量分别严格消失，因为 $DW=0,L_+Z=0$，且被试函数紧支光滑。因此可以只用 $\eta$，得
$$
 |\partial_t T_Rz|\le C R^{-3/2}\|z_0\|_E.
$$
一般 $E_*$ 数据可先用生成元域中数据逼近，再减去有界双曲投影（其像在生成元域）；有界时间连续依赖给相同积分不等式。合并对 $T_R\eta(t)$、$T_Rz_0$ 的界与 $|m_R|\ge c_0$，得到
$$
 |a(t)|+|d(t)|\le C(R^{1/2}+|t|R^{-3/2})\|z_0\|_E .
$$
取 $R=R_0(1+|t|)^{1/2}$ 得结论。最后将传播界代入源项积分，并用 $\sigma=sv$ 对 $[s,\infty)$ 做缩放，$p>5/4$ 保证绝对可积。

**与原问题的关系。** 这里控制同一 Hartree 方程在静态泡 $W$ 上冻结的真实线性化；只去双曲的两个特征向量，相位和尺度均保留在 $E_*$ 中。运动近似背景的线性化还含 $b\Lambda$、辐射反馈和随时间变化的空间系数，且二次以上非线性需另行估计。上式不推出运动系统的同阶传播或原 PDE 的爆破解。该笔记为纸面证明。

## 任意径向力的冻结后向解

不对给定源 $F$ 加正交条件也能选择一条冻结方程的解。设 $P_*,P_+,P_-$ 为上述直和的有界投影，后两者对应特征值 $+e,-e$。对 $s\ge s_0\ge1$，置
$$
 w(s)=-\int_s^\infty e^{(s-\sigma)A}P_*F(\sigma)\,d\sigma
       -\int_s^\infty e^{-e(\sigma-s)}P_+F(\sigma)\,d\sigma
       +\int_{s_0}^s e^{-e(s-\sigma)}P_-F(\sigma)\,d\sigma .
$$
两个双曲积分均为 $O_{p,e}(C_Fs^{-p})$。后一积分可在 $s/2$ 分开，左半区使用 $e^{-es/2}\int_1^\infty\sigma^{-p}d\sigma$，右半区使用 $\sigma^{-p}\le2^ps^{-p}$。第一积分由前文为 $O(C_Fs^{5/4-p})$。因此 $w'=Aw+F$ 的温和解在全能量空间满足 $\|w(s)\|_E\lesssim C_Fs^{5/4-p}$。选定了 $P_-w(s_0)=0$，衰减双曲方向另有可加的齐次解。

特别地，将本轮全空间候选 $v$ 的真实残差转成两实分量的一阶系统源（乘以固定的 $\pm i$ 只随方程移项而定），可在冻结生成元下吸收它，以 $O(s^{-1/12})$ 趋零。在实际运动背景中，$b\Lambda$ 以及系数约为 $s^{-2/3}$ 的单极算子均须进入相应的时变传播估计。
