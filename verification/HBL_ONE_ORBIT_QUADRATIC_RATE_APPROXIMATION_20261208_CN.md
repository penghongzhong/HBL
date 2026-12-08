# 三维临界 Hartree 方程的二次集中近似解

## 结论

考虑径向方程
$$
 i u_t+\Delta u+P(|u|^4)|u|^2u=0,\qquad
 P(f)=\frac{3}{\pi^2}|\cdot|^{-2}*f,\qquad W(y)=(1+|y|^2)^{-1/2}.
$$
以 $\tau=T-t$、$\ell=\tau^2$、$s=(3\tau^3)^{-1}$、$b=2/(3s)=2\ell^{3/2}$ 记时；$dt/ds=\ell^2$。写 $W_\ell(x)=\ell^{-1/2}W(x/\ell)$。本稿给出同一个全空间近似解的构造与证明。原动态速率稿的两个开放环境为 §2.13 与主定理；本稿的纸面命题和辅助 Lean 声明均单独列出。

**命题（近似解）。** 固定一个径向光滑截断 $0\le\chi\le1$，其在单位球上为一，在半径二以外为零。对充分小的 $\delta>0$，存在一个 $-1<d<0$。取
$$
 h(x)=\chi(|x|/\delta)(|x|/2+d|x|^2),\quad
 D=\Delta h+P(h^4)h^3,\quad H=D-|x|^{-1}.
$$
存在显式径向 $v(t)\in H^1(\mathbb R^3)$，在 $t\uparrow T$ 时满足
$$
 \|v-W_\ell-ih-\tau H\|_{\dot H^1_x}\lesssim_\delta s^{-5/12},
 \qquad \|v-ih-\tau D\|_{L^2_x}\lesssim_\delta \tau^{7/4}.
$$
特别地，$\|v-W_\ell-ih\|_{\dot H^1_x}=O_\delta(s^{-1/3})$。令 $U(s,y)=\ell^{1/2}v(t,\ell y)$、$\Lambda=1/2+y\cdot\nabla$、$N(a)=P(|a|^4)|a|^2a$。在整个 $\mathbb R^3$ 有
$$
 \|\mathcal F_b(U)\|_{\dot H^1_y}
   =\|i U_s+\Delta U+N(U)+ib\Lambda U\|_{\dot H^1_y}
   \lesssim_\delta s^{-4/3}.
$$
相应物理残差 $E=i v_t+\Delta v+N(v)$ 在 $t\uparrow T$ 时一致满足 $\|E(t)\|_{\dot H^1_x}\lesssim_\delta 1$，因而 $\int_t^T\|E(t')\|_{\dot H^1_x}\,dt'\lesssim_\delta s^{-1/3}$。这些估计使用由 $v$ 自身产生的非局部势。文末给出从近似解走到精确解尚缺的分析。

## 构造与两个匹配条件

用原稿 §2.5 的径向代表 $X$ 解第一单极方程 $L_+X=W^3$，其中 $L_+=-\Delta-DN(W)|_{\mathbb R}$。所取代表有界，并满足 $X(\infty)=-\pi/8$。记 $X_\infty=-\pi/8$。由 $P(W^4)=3W^2$ 及 $|P(W^3X)|\lesssim1$，径向方程给出 $|(r^2X')'|\lesssim r^2\langle r\rangle^{-3}$。有界性消去原点积分常数。故 $X'=O(r)$ 于零，$X'=O(r^{-2}\log(2+r))$ 于无穷；代回方程得 $|\partial_r^j X|\lesssim\langle r\rangle^{-j}$，$j=1,2$。这里 $r=|y|$，$\langle r\rangle=(1+r^2)^{1/2}$。零处的局部有界性也可由半线正则 Green 代表 $\xi(0)=0$、$\xi'(0+)$ 有限和 $X=\xi/r$ 得到。[第一单极方程及定量尾部](../HBL/MonopoleFirstCorrectionCertified.lean)

终端辐射由**同一个** $h=h_d$ 满足
$$
 6d=X_\infty P(h_d^4)(0),\qquad P(h_d^4)(0)=\frac{12}{\pi}\int_0^{2\delta}h_d(r)^4\,dr.
$$
对 $d\in[-1,1]$，该积分为正，量级 $\delta^5$，对 $d$ 的导数为 $O(\delta^6)$。故充分小的 $\delta$ 给出唯一 $d\in[-1,1]$，且 $-1<d<0$。对项目的标准截断，下方 Lean 文件给出显式范围 $0<\delta\le1/8$。由于 $\Delta h=1/|x|+6d$ 于零附近，$H=6d+O(|x|^3)$，在支集外 $H=-1/|x|$。原点余项的前三阶径向导数依次损失一幂，远处 $|\partial_r^j H|\lesssim r^{-1-j}$。所需势导数可移至 $h^4$ 上，核局部可积。特别地 $H\in\dot H^1$、$\nabla\Delta H\in L^2$，$D\in L^2$。

另一匹配条件来自相位响应。定义
$$
 k(r)=r^2/4-r\arctan r+\log(1+r^2)+\arctan(r)/r-1,\quad k(0)=0,
 \qquad B_1=Wk,\quad J=B_1-r/4.
$$
$k$ 在原点为光滑偶函数。直接求导得 $2W'k'+W\Delta k=-\Lambda W$，因而 $(\Delta+3W^4)B_1=-\Lambda W$。$J$ 在无穷趋于 $-\pi/2$；对 $r\ge1$，$|\partial_r^jJ|\lesssim r^{-j}$，$j=1,2,3$。写
$$
 R=\sqrt s,\qquad \chi_R=\chi(r/R),\qquad d_R=1-\chi(r/(4R)).
$$
令 $c=\ell P(h^4)(0)$，构造
$$
 A=W+c\chi_RX,\quad z_0=\sqrt\ell\,h(\ell y),\quad
 Y=z_0+b\chi_RJ,\quad q=\ell\,d_R H(\ell y),\qquad U=A+q+iY.
$$
当 $r\le R$ 时 $Y=bB_1+d\ell^{5/2}r^2$。这使原点附近的 $r/4$ 项精确相消，$Y$ 在此光滑。对充分大的 $s$，$cR\lesssim s^{-1/6}$，故 $|A|\lesssim\langle r\rangle^{-1}$、$|\nabla A|\lesssim\langle r\rangle^{-2}$。另一个精确等式为 $\ell^{-1/2}c X_\infty=6d\tau$，使内区实幅度校正的常数尾与外区时间一阶系数的常数对齐。

## 静态核心

记 $X_R=\chi_R X$，定义 $S(A)=\Delta A+N(A)+c A^3$。Taylor 展开给出
$$
 S(A)=c(W^3-L_+X_R)+[N(A)-N(W)-cDN(W)X_R]+c(A^3-W^3).
$$
第一项中的截断损失满足 $\|W^3-L_+X_R\|_{\dot H^1}\lesssim R^{-3/2}$。事实上将 $L_+X=W^3$ 乘 $\chi_R$ 并交换截断，乘法势彼此交换，Laplacian 产生 $2\nabla\chi_R\cdot\nabla X+X\Delta\chi_R$，其梯度范数为 $O(R^{-3/2})$。自由外尾 $(1-\chi_R)W^3$ 的梯度更小。非局部交换子由
$$
 W^3P((1-\chi_R)W^3X),\qquad
 (1-\chi_R)W^3P(W^3X)
$$
控制。第一个势及其一阶导数的 $L^\infty$ 界为 $O(R^{-2}),O(R^{-3})$：用 $r=Ru$ 缩放后，源和导数由截去单位球的 $|u|^{-3},|u|^{-4}$ 控制，它们与 $|\,\cdot\,|^{-2}$ 的卷积一致有界（奇点局部可积，远端可用 Hölder）。第二个势及其导数在全空间一致有界，而外部 $W^3$ 的 $L^2$ 范数为 $O(R^{-3/2})$。

记 $D=A^4-W^4-4cW^3X_R$。由于 $|cX_R|\lesssim W$，展开得 $|D|\lesssim c^2\langle r\rangle^{-2}$，$|\nabla D|\lesssim c^2\langle r\rangle^{-3}$。两个 Riesz 势 $P(D),\nabla P(D)=P(\nabla D)$ 一致为 $O(c^2)$。将二次 Taylor 余项写成
$$
 P(D)A^3+P(W^4)(3c^2WX_R^2+c^3X_R^3)
             +4cP(W^3X_R)(A^3-W^3).
$$
用 $P(W^4)=3W^2$、$\|P(W^3X_R)\|_{W^{1,\infty}}\lesssim1$、$\|A^3-W^3\|_{H^1}\lesssim c$，逐项求一阶导数即得 $O(c^2)$。例如中项由 $c^2W^3$ 及其一阶符号界控制。于是
$$
 \|S(A)\|_{\dot H^1}\lesssim cR^{-3/2}+c^2.
$$

## 运输、拉普拉斯算子与相位的抵消

记 $T_b=\partial_s+b\Lambda$。$T_b z_0=0$，$|c'|\lesssim c/s$。在重标度坐标下直接求导和缩放给出
$$
 \|T_bA-b\Lambda W\|_{\dot H^1}\lesssim s^{-1}c\sqrt R,\qquad
 \|T_bY\|_{\dot H^1}\lesssim s^{-2}\sqrt R.
$$
这里 $\|\nabla(\chi_R J)\|_2+\|\nabla\Lambda(\chi_RJ)\|_2\lesssim\sqrt R$，对 $X$ 同理。$s\partial_s\chi_R$ 仍为尺度 $R$ 的截断。$J$ 在原点的单独径向斜率只在这些一阶或带 $y\cdot\nabla$ 的界中使用。

记 $a=\delta/\ell$，取 $s$ 充分大使 $a>8R$。在 $r\le R$，
$$
 \Delta Y+3W^4Y+b\Lambda W
 =d\ell^{5/2}(6+3W^4r^2).
$$
其中常数项在开球内的梯度为零。在 $R<r<a$，同一个场可写为 $Y=b(r/4+\chi_RJ)+d\ell^{5/2}r^2$。除曲率项外，算子作用的结果为
$$
 b(1-\chi_R)\bigl[1/(2r)+3W^4r/4+\Lambda W\bigr]
     +b(2\nabla\chi_R\cdot\nabla J+J\Delta\chi_R).
$$
方括号及其一阶导数分别为 $O(r^{-3})$、$O(r^{-4})$，第二项的梯度范数是 $O(bR^{-3/2})$。对上述两个区域合计，曲率项贡献至多 $C\ell^{5/2}\|\nabla(W^4r^2)\|_2$。在 $r\ge a$ 的固定物理截断带，$\|\nabla\Delta z_0\|_{L^2(r\ge a)}\lesssim_\delta\ell^2$，由物理变量伸缩直接得到。此处 $b\Lambda W$ 的外尾梯度范数至多 $Cb/\sqrt a=O_\delta(\ell^2)$。余下 $3W^4Y$ 的梯度由 $|Y|\lesssim b r$、$|Y'|\lesssim b$ 控制。各区域均在**同一光滑过渡场**上估计梯度，无须对指示函数作分布微分。于是
$$
 \|\Delta Y+3W^4Y+b\Lambda W\|_{\dot H^1}\lesssim_\delta \ell^2+bR^{-3/2}.
$$

对 $q$，未截断场满足 $T_b[\ell H(\ell y)]=-(b/2)\ell H(\ell y)$。其 $\dot H^1$ 界为 $Cb\sqrt\ell$；$\Delta[\ell H(\ell y)]$ 的 $\dot H^1$ 界为 $C\ell^{5/2}$。在 $r\sim R$，因 $H=6d+O((\ell r)^3)$ 且 $\ell R<\delta$，截断的额外贡献分别为 $Cb\ell\sqrt R$ 和 $C\ell R^{-3/2}$。在 $r<4R$ 该场恒零。因此
$$
 \|T_bq\|_{\dot H^1}+\|\Delta q\|_{\dot H^1}
 \lesssim_\delta b\sqrt\ell+\ell^{5/2}+b\ell\sqrt R+\ell R^{-3/2}.
$$

## 来自同一全空间场的势

设 $P_A=P(A^4)$，$P_W=P(W^4)=3W^2$，
$$
 p=P(|A+q+iY|^4-A^4).
$$
有一致界
$$
 |P_A|\lesssim\langle r\rangle^{-2},\quad
 |\nabla P_A|\lesssim\langle r\rangle^{-3},\quad
 \|P_A-P_W\|_{W^{1,\infty}}\lesssim c .
$$
前二式可在 $r\ge 2$ 把 $|y-y'|<r/2$ 附近的导数移到密度及尺度 $r$ 的分割函数上，使用 $|A|^4\lesssim\langle r'\rangle^{-4}$ 与 $|\nabla(A^4)|\lesssim\langle r'\rangle^{-5}$。在远离核奇点的部分，直接使用密度的有限质量以及核的一阶导数。最后一式由 $|A^4-W^4|\lesssim c\langle r\rangle^{-3}$ 和相应一阶导数界得到。

先令 $q=0$ 展开增量密度 $Y^4+2A^2Y^2$。未修正的 $z_0^4$ 给出势 $\ell P(h^4)(\ell y)$。在 $r\le 2R$ 内，$|Y-z_0|\lesssim b$，$|\nabla(Y-z_0)|\lesssim b/\langle r\rangle$；因而 $|Y^4-z_0^4|\lesssim b^4\langle r\rangle^3$，$|\nabla(Y^4-z_0^4)|\lesssim b^4\langle r\rangle^2$。区外两密度相同。对半径 $2R$ 的球积分核，相应势及其梯度分别为 $O(b^4R^4)$ 和 $O(b^4R^3)$。两者均为 $O(\ell^2)$。对 $A^2Y^2$，因 $|Y|\lesssim b\langle r\rangle$、$|Y'|\lesssim b$，密度和梯度均为 $O(b^2)$，且支于 $r\le D_1/\ell$，其中 $D_1>2\delta$ 固定。两势均为 $O(b^2/\ell)=O(\ell^2)$。球上核积分界在所有观测点处一致。

再加入 $q$。它仅支于 $r\ge4R$，在此处 $A=W,\ Y=z_0$。当 $4R\le r\le D_1/\ell$ 时，
$$
 |q|\lesssim\ell,\quad |q'|\lesssim\ell/r,\quad
 |q|\lesssim W,\quad |z_0|\lesssim br,\quad |z_0'|\lesssim b.
$$
新增四次密度受 $C(|q|W^3+|q|Wz_0^2)\lesssim C(\ell r^{-3}+\ell^3)$ 控制，梯度多一个 $1/r$。常数项的势与势梯度至多 $C\ell^2$。将 $r\ge4R$ 的 $r^{-3}$ 尾项按 $R$ 缩放，其势和梯度分别至多 $C\ell R^{-2}$ 与 $C\ell R^{-3}$。在 $r>D_1/\ell$ 有 $q=-1/r$、$Y=0$，新增密度及其一阶导数为 $O(r^{-4})$、$O(r^{-5})$，相应的势全局至多 $C\ell^3$、$C\ell^4$。各区域可光滑分割。由物理固定势的有界一阶导数，得到
$$
 \|p\|_\infty\lesssim_\delta\ell,\qquad
 \|\nabla p\|_\infty\lesssim_\delta\ell^2,\qquad
 |p(y)-c|\lesssim_\delta\ell^2\langle r\rangle.
$$

## 三次因子与全空间残差

令 $C(g)=|g|^2g$。先展开 $C(A+iY)$，势始终取已经算出的 $P_A+p$。扣除静态核心 $S(A)$ 和虚部线性项 $3iW^4Y$，剩余实部是
$$
 (p-c)A^3+(P_A+p)AY^2,
$$
虚部是
$$
 (P_A-P_W)W^2Y+P_A(A^2-W^2)Y+p A^2Y+(P_A+p)Y^3 .
$$
这是逐项等式，未要求 $Y/W$ 一致小。第一实项由 $\|A^3\|_2+\|\langle r\rangle\nabla A^3\|_2\lesssim1$ 得 $O(\ell^2)$。前三个虚项分别有如下 $\dot H^1$ 界：
$$
 Cc\ell,\qquad Ccb,\qquad C(\ell b+\ell^3).
$$
确实，$\|W^2Y\|_2+\|A^2Y\|_2\lesssim b\ell^{-1/2}$，其梯度范数均为 $O(b)$。而 $|A^2-W^2|\lesssim c\langle r\rangle^{-1}$，$|\nabla(A^2-W^2)|\lesssim c\langle r\rangle^{-2}$，可用 $P_A$ 的衰减积分。

对两个剩余的乘积，只需在 $r\le D_1/\ell$ 内积分。在 $r\le1$ 的梯度界分别为 $O(b^2)$、$O(b^3)$。在其余支集上，$|AY^2|\lesssim b^2r$、$|Y^3|\lesssim b^3r^3$，一阶导数各损失一个 $r$。结合势与势梯度界，直接对径向测度 $r^2 dr$ 积分得
$$
 \|(P_A+p)AY^2\|_{\dot H^1}
 \lesssim b^2(1+\ell\ell^{-3/2}+\ell^2\ell^{-5/2}),
$$
$$
 \|(P_A+p)Y^3\|_{\dot H^1}
 \lesssim b^3(1+\ell^{-3/2}+\ell\ell^{-7/2}+\ell^2\ell^{-9/2}).
$$
两者均为 $O(\ell^2)$ 或更小。

完整场还多出 $(P_A+p)[C(A+q+iY)-C(A+iY)]$。在 $4R\le r\le D_1/\ell$，$|q|\lesssim br$，$|q'|\lesssim b$，因为 $R\sqrt\ell\to\infty$。故在半径 $m$ 的二进壳上三次差和它的一阶导数分别受
$$
C(b/m+b^2m+b^3m^3),\qquad C(b/m+b^2m+b^3m^3)/m
$$
控制。势与梯度受 $C(m^{-2}+\ell)$ 与 $C(m^{-2}+\ell)/m$ 控制。于是每壳梯度范数至多为 $C(m^{-2}+\ell)m^{1/2}(b/m+b^2m+b^3m^3)$。六幂指数为 $-5/2,-1/2,3/2,-1/2,3/2,7/2$。逐项几何求和，各项不超过 $C\ell^2$。例如第一项为 $O(bR^{-5/2})$，最后一项为 $O(\ell b^3\ell^{-7/2})$。在 $r>D_1/\ell$ ，三次差与其梯度至多 $Cr^{-3}$、$Cr^{-4}$，乘入势后尾部梯度范数也小于 $C\ell^2$。这一步包括真实总势在有实部 $q$ 的外侧作用。

合并各节，主导界为 $O(\ell^2)+O(b\sqrt\ell)=O(s^{-4/3})$。例如核心截断的 $cR^{-3/2}$ 和运输的 $s^{-1}c\sqrt R$ 都是 $O(s^{-17/12})$。由于 $\|\mathcal F_b(U)\|_{\dot H^1_y}=\ell^2\|E\|_{\dot H^1_x}$ 且 $dt=\ell^2ds$，所述物理残差积分随即得到。

## 终端展开与有限质量

扣除 $W_\ell+ih+\tau H$，重标后的差恰为
$$
c\chi_R X+i b\chi_RJ+(d_R-1)\ell H(\ell y).
$$
各项梯度范数之和至多 $C(c+b+\ell)\sqrt R=O(s^{-5/12})$。第三项使用 $H=6d+O((\ell r)^3)$ 和 $\ell R\ll1$。回到物理变量，$\|\tau H\|_{\dot H^1}=O(s^{-1/3})$。对 $L^2$，上面三个紧支项的物理范数至多 $C\ell(c+b+\ell)R^{3/2}=O(\tau^{7/4})$。另有
$$
 \|W_\ell-\tau/|x|\|_2=\ell\|W-1/|y|\|_2=O(\tau^2),
$$
因为差在无穷为 $O(r^{-3})$，在原点为 $O(r^{-1})$。由 $D=|x|^{-1}+H\in L^2$ 得第二个终端展开和 $v(t)\in H^1$。在每个固定正环带上还有 $v(T-\tau)=ih+\tau D+O_{\rm loc}(\tau^5)$，因为此处两个内截断最终消失，$d_R=1$，而 $W_\ell=\tau/|x|+O_{\rm loc}(\tau^5)$。

这一阶外场由精确方程强制给出。具体说，任何满足 $u=W_\ell+ih+o_{\dot H^1}(1)$ 的精确解，在固定正环带上都必须有 $\partial_tu\to-D$ 于分布意义。Sobolev 与 Hardy–Littlewood–Sobolev 不等式给出 $N:\dot H^1\to L^{6/5}$ 在有界集上 Lipschitz。还可将 $|W_\ell+ih|^4$ 展开成 $W_\ell^4+2W_\ell^2h^2+h^4$；$P(W_\ell^4)=3\ell/(\ell^2+|x|^2)$ 在固定正环带上趋零，$W_\ell^2h^2\to0$ 于 $L^{3/2}$（分成小球及其外部，应用 Hölder）。这就可在 $u_t=i(\Delta u+N(u))$ 中取弱极限。所构造的 $v$ 满足这个必要的终端条件。

## 与原主定理之间的缺口

按 $\ell=\tau^2$，原稿记号对应 $\nu=3/2,\ \gamma_0=0$。找回的《a=1v19_CN_readable.tex》（SHA-256 为 03995bb1710b7ba6d0958cfd2e93ce31720dc69e0076c7bfea8eebf0671f1086）在第 5393–5417 行对完整 Hessian 要求固定慢乘法项加时间可积余项。第 6112 行的结论只针对远区贡献，第 6163 行及第 6357 行起将分解用于完整算子。在固定内区环带上，可将探针和观测支集分离，此时任何局部乘法项对该观测贡献为零；内区相位在非局部 Hessian 中仍产生耦合。已有严格障碍的适用条件和探针见单独审计。该稿不能直接补出本命题所需的精确解。

若 $e=u-v$，还需对沿同一条 $v$ 的完整时变线性化建立后向估计，并吸收同一方程非线性余项及处理不稳定模和尺度、相位方向。单凭 $\int_t^T\|E\|_{\dot H^1}\,dt=O(\tau)$ 无法推出此步。裸泡在该时间段的临界时空范数满足 $\int^T\|W_\ell\|_{L^{10}_x}^{10}\,dt=C\int^\infty ds=\infty$；有限临界时空范数的长时间扰动定理无法直接给出统一常数。若仅按单位传播范数把残差积分成 $s^{-1/3}$，其平方在 $s$ 时间中亦不可积。这里的构造给出同一个源和同一条背景；原不带外力方程的二型爆破解及其速率仍待证明。

在静态泡 $W$ 上可以再走一步。去掉一对双曲特征模后，截断两个阈值方向并使用二次型强制性，得到冻结传播群的 $C(1+|t|)^{1/4}$ 界。双曲分量用指数核单独求解，可对**无正交限制**的同一残差构造冻结后向解，其能量范数为 $O(s^{-1/12})$。实际候选另有尺度漂移与时变非局部势，需对它们证明估计。[冻结传播与终端积分的证明](HBL_QUADRATIC_FROZEN_PROPAGATION_20261208_CN.md)

## 严格 Lean 核验与原稿台账

| 模块 | 已检查的声明数 | 范围 | 严格检查 |
|---|---:|---|---|
| [GaugePhysical](https://github.com/penghongzhong/HBL/blob/6f92cbe6d9d62dbf2a648da43e4dfc47a773bd3c/HBL/TypeIIDynamicSelection/GaugePhysical.lean) | 4 | 空间相位对非局部非线性、线性化的协变性，以及拉普拉斯和重标度残差的变换 | [通过](https://github.com/penghongzhong/HBL/actions/runs/48013639323/job/147297300127) |
| [GaugedBubbleCore](https://github.com/penghongzhong/HBL/blob/b4fb1f1f220efbdd17877f1196eb40f190b3ecd5/HBL/TypeIIDynamicSelection/GaugedBubbleCore.lean) | 5 | 显式相位的导数、尺度漂移的精确消去、截断内区的真实残差 | [通过](https://github.com/penghongzhong/HBL/actions/runs/48014058217/job/147298699315) |
| [PolynomialOuterMatch](https://github.com/penghongzhong/HBL/blob/e4e7112021b66b861a7b098a389d074a6a56323a/HBL/TypeIIDynamicSelection/PolynomialOuterMatch.lean) | 3 | 自由外场方程、首相位线性尾界、原泡和首相位的物理匹配 | [通过](https://github.com/penghongzhong/HBL/actions/runs/48013783122/job/147297785933) |
| [RadiationCurvature](https://github.com/penghongzhong/HBL/blob/f21237fd4c64db1ee55fcbd2bd7f986021fd1048/HBL/TypeIIDynamicSelection/RadiationCurvature.lean) | 2 | 同一终端辐射的真实四次矩、给定范围内匹配曲率的存在唯一性 | [通过](https://github.com/penghongzhong/HBL/actions/runs/48015047182/job/147301955554) |

四项作业均使用仓库锁定的 Lean 4.35.0-rc3 与 Mathlib 提交 `a98628e16c11f5167f16124105ddce53efa9bfe5`，以 `--trust=0 -DwarningAsError=true` 检查并逐声明审计传递公理。允许的公理为 `propext`、`Classical.choice`、`Quot.sound`。四模块合计 14 条声明。全空间残差估计及终端展开在上文给出纸面证明，未计入这些 Lean 声明。

- [既有动态 Hessian 固定探针及两项待验收环境](https://github.com/penghongzhong/HBL/blob/b9042a0bcec92e19ab03c03db4a43385fdb77d44/verification/HBL_DYNAMIC_213_FROZEN_HESSIAN_L1_20261208_CN.md)
- [v7 暂停时的固定提交与 18/50 交接台账](https://github.com/penghongzhong/HBL/blob/00123d64e1498f83f6e31d22bc7ef0f1633ee427/HBL/V7/RESUME_20261206_CN.md)
- [另一条近似场的自相似环及外区残差证明](HBL_QUADRATIC_OUTER_REGION_20261208_CN.md)。该附件的外区指数仅适用于附件中定义的背景。
