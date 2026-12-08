# 同一二次集中轨道的质量、能量与尺度配对

写 $P(f)=(3/\pi^2)|\cdot|^{-2}*f$，$N(w)=P(|w|^4)|w|^2w$，$\Lambda=1/2+x\cdot\nabla$，$(f,g)=\Re\int f\bar g$。用 $M(w)=\|w\|_2^2/2$ 及
$$
 L(w)=\tfrac12\|\nabla w\|_2^2-\tfrac18\int |w|^4P(|w|^4),\qquad
 L'(w)=-\Delta w-N(w).
$$
取 $\tau=T-t,\ell=\tau^2$。以正文二阶核心与常数桥校正的全空间场 $v$ 为输入，记 $\varepsilon(\tau)=\tau$、$E_v=i v_t+\Delta v+N(v)$，故 $\|E_v\|_{\dot H^1}\lesssim\varepsilon(\tau)$。若采用二阶核心未加常数桥的场，相同证明可用 $\varepsilon=\tau^{1/4}$；若采用一阶核心，则可用 $\varepsilon=1$。

**定理。** 可取四个固定的实径向光滑函数，支集均在与原点分离的小物理环带上，使
$$
 w=v+i\sum_{j=1}^3 a_j(t)g_j +z(t)g_4,\qquad |a|+|z|=O(\tau^2),\qquad |a'|+|z'|=O(\varepsilon(\tau)).
$$
在所有充分晚的时刻，$M(w)=M(ih)$，$L(w)=L(W)+L(ih)$，$P(|w|^4-|v|^4)(0)=0$。其真实物理残差 $E_w=i w_t+\Delta w+N(w)$ 满足
$$
  \|E_w\|_{\dot H^1}\lesssim\varepsilon(\tau),\qquad
  (E_w,iw)=(E_w,w_t)=(E_w,\Lambda w)=0.
$$
因而也与固定终端 $T$ 的时空伸缩切向量 $-\Lambda w+2\tau w_t$ 实正交。原全空间终端 $\dot H^1$、$L^2$ 一阶展开及有限质量保留。固定正环带上的时间一阶余项为 $O_{\rm loc}(\tau^2)$。这是同一运动场的逐时精确积分恒等式；用于控制后向传播还须对时变生成元的真实对偶演化作估计。

## 两个守恒量的基准偏差

写 $B=W_\ell$、$v=P_1+iI$。本节 $P_1$ 表示实部，$P(\cdot)$ 一直表示 Riesz 势。由构造，$\|P_1-B\|_{\dot H^1}=O(\tau)$、$\|P_1\|_2=O(\tau)$。$I=h+e_I$，$e_I=2\tau^2\chi_RJ$ 支于 $|x|\lesssim\sqrt\tau$，点态为 $O(\tau^2)$，$\|e_I\|_{\dot H^1}=O(b\sqrt R)=O(\tau^{9/4})$。于是 $M(v)-M(ih)=O(\tau^2)$。

还有 $L(v)-L(B)-L(ih)=O(\tau^2)$。先对 $B+ih$，其动能无交叉项。势能的密度分解为 $B^4+h^4+C$，$C=2B^2h^2$ 支于固定球并逐点为 $O(\ell)$，因为 $B^2=\ell/(\ell^2+r^2)$ 且 $h=O(r)$。$\int B^4=O(\ell)$，$P(B^4)=3B^2$，$P(h^4)=O(1)$，$P(C)=O(\ell)$。逐项配对得到势能交叉项 $O(\ell)$。实导数 $\Re L'(B+ih)$ 在 $\dot H^{-1}$ 中为 $O(\tau)$。事实上 $-\Delta B=P(B^4)B^3$，扣除此项，含 $B^3$ 的项由 $\|B^3\|_{6/5}=O(\ell)$ 控制，而含 $Bh^2$ 的项，由 $P(B^4)=3B^2$ 产生的部分为 $3B^3h^2$，其 $L^{6/5}$ 范数至多 $C_\delta\|B^3\|_{6/5}=O(\ell)$；其余此类项受 $C B h^2$ 控制，在固定物理球内的 $L^{6/5}$ 范数为 $O(\tau)$。虚导数在 $\dot H^{-1}$ 中一致有界。能量在有界 $\dot H^1$ 球上有一致有界的二次微分（Sobolev 和 HLS 作用于八线性展开）。因此在 $B+ih$ 处对 $(P_1-B)+ie_I$ 作 Taylor 展开即得所述能量偏差。

## 基准的尺度配对

能量在 $w(x)\mapsto\lambda^{1/2}w(\lambda x)$ 下不变，故 $(L'(w),\Lambda w)=0$，同理 $\int D\Lambda h=0$，其中 $D=\Delta h+P(h^4)h^3$。这些配对对本文的具体有限时刻剖面良定，可由截断积分或在 $\dot H^1$ 中对伸缩求导。下证
$$
|(i v_t,\Lambda v)|\lesssim\tau^2 .
$$
将其展开成两实分量，绝对值等于 $|\int (P_{1,\tau}\Lambda I-I_\tau\Lambda P_1)|$。由 $J,rJ'$ 一致有界，
$$
 |e_I|+|\Lambda e_I|\lesssim \tau^2{\bf1}_{r\lesssim\sqrt\tau},\quad
 |I_\tau|\lesssim \tau{\bf1}_{r\lesssim\sqrt\tau}.
$$
靠近核心 $|\Lambda P_1|\lesssim\tau/r+\tau$，$|P_{1,\tau}|\lesssim r^{-1}+1$。为核对对时间的微分，物理实部写成
$$
 P_1=B+\tau d_RH(x)+\tau^{-1}\chi_R\bigl(mX(x/\ell)+m^2T_2(x/\ell)\bigr)+\tau H_0(1-\chi_R-d_R),
$$
其中 $H_0=6d$，最后一项是物理常数桥，只支于 $r\asymp\sqrt\tau$。它的 $\tau$ 导数和 $x\cdot\nabla$ 后除以 $\tau$ 均是该壳上一致有界的函数，因为两个截断均依赖于 $r/\sqrt\tau$。其时间导数乘 $\Lambda h=O(r)$ 积分至多 $C\tau^2$。$T_2$ 为二阶椭圆校正，$\chi_R,d_R$ 的物理支撑半径为常数倍 $\sqrt\tau$。$m=O(\tau^2)$、$\tau|m_\tau|\lesssim\tau^2$，$X,rX'$ 有界，$T_2=O(\log(2+r))$、$rT_2'$ 有界。故除 $B_\tau+H(x)$ 外，$P_{1,\tau}$ 的各项均支于 $r\lesssim\sqrt\tau$，大小为 $O(1)$。$B=\tau/(r^2+\tau^4)^{1/2}$ 给
$$
|B_\tau-1/r|\lesssim \frac{\tau^4}{r(r^2+\tau^4)}.
$$
乘 $|\Lambda h|\lesssim r$ 于固定支集积分得到 $O(\tau^4)$。另有局部 $O(1)$ 乘 $|\Lambda h|$ 的贡献 $O(\tau^2)$。因 $H=D-1/r$，得 $\int P_{1,\tau}\Lambda h=\int D\Lambda h+O(\tau^2)$。其余两项由上述局部界积分给 $O(\tau^3)$。这就证得尺度配对估计。

## 固定物理环带的三条约束

记 $w_{a,z}=v+i\sum a_jg_j+zg_4$。为 $|z|\le\tau$ 解三条代数方程 $M(w_{a,z})=M(ih)$、$L(w_{a,z})=L(W)+L(ih)$ 及 $P(|w_{a,z}|^4-|v|^4)(0)=0$。第三条只在所选环带上积分。对应于三个虚方向的极限微分行，略去非零常数后，由 $h,-D,h^3/r^2$ 给出。在 $0<r<\delta$，$h=r/2+dr^2$ 且 $d<0$。$D/h=2/r^2+O(1/r)$，而 $h^2/r^2=(1/2+dr)^2$ 为非常数。故三个权线性无关，可在三个不同点选择满秩取值矩阵，再取各点附近非负光滑径向凸起，保持满秩。第四条取实方向 $g_4$，支于同一小正半径范围，使 $\int g_4\Lambda h\ne0$。可将它的支集也与前三个分开。

在所选环带上 $v=ih+\tau D+O_{C^1}(\tau^5)$ 且 $v_t=O(1)$。上述三个虚方向的微分趋于所给行。对于能量一行，使用 $P(B^4)=3B^2\to0$ 于固定正环带及 $P(2B^2h^2)=O(\ell)$，再用 $L'$ 在能量球上的 Lipschitz 界处理 $v-(B+ih)$。三条方程对 $a,z$ 的二阶导数一致有界，其中矩的变化仅在环带内积分。基准处对实方向的导数均为 $O(\tau)$，能量一行由前节的实导数估计和 $\|v-(B+ih)\|_{\dot H^1}=O(\tau)$ 得到。由带一致常数的有限维隐函数定理存在 $a=a(\tau,z)$，对 $|z|\le\tau$ 有
$$
 |a|\lesssim \tau^2+\tau |z|+z^2\lesssim\tau^2,\qquad
 |a_z|\lesssim \tau+|z| .
$$
只在 $\tau>0$ 求微分，实际剖面对此变量的连续依赖足够。这里的矩约束使固定的外场改动在泡中心不引入新的常势。

## 保持残差阶的微分估计

先固定一对满足上述代数约束的 $a,z$，把它们作为常数求偏导。令 $E_{a,z}=i v_t+\Delta w_{a,z}+N(w_{a,z})$。有 $\|E_{a,z}\|_{\dot H^1}\lesssim\varepsilon(\tau)$。说明如下。$\rho=|w_{a,z}|^4-|v|^4$ 支于固定环带，$\|\rho\|_{W^{1,\infty}}\lesssim |a|+\tau|z|+z^2=O(\tau^2)$，实扰动的线性系数含 $\Re v=O(\tau)$ 及其一阶导数。于是 $p=P(\rho)$ 的全局梯度及上确界均为 $O(\tau^2)$，并且 $p(0)=0$，故 $|p(x)|\lesssim \tau^2\min(1,|x|)$。由显式场和 $|B|^2=\ell/(r^2+\ell^2)$，有 $\sup_x\min(1,|x|)|v|^2\lesssim1$。因而
$$
 \|p|v|^2v\|_{\dot H^1}\lesssim\tau^2(\|v\|_6^3+\|v\|_{\dot H^1}).
$$
剩下的三次因子差支于固定环带，其一阶范数为 $O(|a|+|z|)\lesssim\tau$。该环带上 $P(|v|^4)$ 及梯度一致有界（可用上一稿在 $r\sim\ell^{-1}$ 的分解及缩放，也可将局部平滑密度和远端泡密度分开）。$\Delta(w_{a,z}-v)$ 的梯度范数亦为 $O(\tau)$。从而固定参数物理残差的上界成立。

在这三条约束中对 $\tau$ 求偏导，保持 $z$ 固定，得 $|a_\tau|\lesssim\varepsilon(\tau)$。实际上固定 $a,z$ 时，质量和能量的偏导绝对值分别由 $\|E_{a,z}\|_6\|w_{a,z}\|_{6/5}$ 与 $\|E_{a,z}\|_{\dot H^1}\|L'(w_{a,z})\|_{\dot H^{-1}}$ 控制。这来自 $i\partial_t w_{a,z}=L'(w_{a,z})+E_{a,z}$ 的 Hamilton 恒等式。$\|w_{a,z}\|_{6/5}\lesssim1$ 由固定球内的 $L^6$ 界及球外的 $O(\tau^5r^{-3})$ 尾得到。$L'(w_{a,z})$ 的负一阶范数由能量范数控制。显式场在每个正 $\tau$ 对能量求微分及作配对均合法；例如 $L'(w_{a,z})\in L^2$，可先用 $L^2$ 实配对消去 $(L',iL')$，再以对偶估计剩项。矩差仅在固定环带求导，原场 $v_\tau$ 及空间一阶导数在那里一致有界，故矩差的偏导为 $O(|a|+|z|)=O(\tau)$。最后乘有界逆矩阵即可。

## 使尺度配对精确为零的一维方程

置 $G=\sum a_jg_j$，$J_z=\int g_4\Lambda(I+G)$，$K_j=\int g_j\Lambda(P_1+zg_4)$。有 $|J_z|\ge c_0>0$，$|K|\lesssim\tau+|z|$。现在以 $\tau$ 为时间，希望 $(i w_\tau,\Lambda w)=0$；变为
$$
 (J_z-K\cdot a_z) z_\tau=-(i v_\tau,\Lambda w)+K\cdot a_\tau.
$$
这里 $a_\tau$ 为固定 $z$ 的偏导。分母有正的绝对值下界。右边第一项由基准尺度配对及固定环带上的 $v_\tau$ 界控制，大小 $O(\tau^2+|a|+|z|)$。第二项为 $O(\tau\varepsilon(\tau))$。在 $|z|\le\tau$ 的区域内因此有 $|z_\tau|\le C\tau$。在任意小 $\tau_0>0$ 处从 $z(\tau_0)=0$ 向正 $\tau$ 解，取终点足够小且独立于 $\tau_0$，积分给 $|z|\le C\tau^2$，因而保持在该区域。把解在 $[0,\tau_0]$ 延为零，用等度连续性取 $\tau_0\downarrow0$ 子列；对远离零的闭区间由常微分方程的连续性通过极限。即得 $z(0)=0$ 的一条解。实际 $|a|+|z|=O(\tau^2)$，两种系数的全时间导数均为 $O(\varepsilon(\tau))$。加上系数导数后的真实残差仍为 $O(\varepsilon(\tau))$。

最后由实际 $w$ 的质量与能量恒定，
$$
 (E_w,iw)=\partial_t M(w)=0,\qquad (E_w,w_t)=-\partial_t L(w)=0.
$$
由伸缩不变性及刚解的常微分方程，$(E_w,\Lambda w)=(i w_t,\Lambda w)=0$。所有配对属于同一场、同一时刻。物理全空间误差的重标范数等于 $\ell^2\|E_w\|_{\dot H^1}$，在二阶核心与常数桥情况下为 $O(s^{-5/3})$。此阶仍是该修正的下界。取一个比四个固定支集更靠近零的充分小的正环带。对于原场，该环带上 $\tau^{-1}\Re E_v\to F_1=\Delta D+P(h^4)h^2D$ 于 $C^1$，$F_1'(r)=7P(h^4)(0)/4+O(r)$。校准项及其时间和空间导数在环带上都为零。剩余变化仅由 $p=P(|w|^4-|v|^4)=O_{C^1}(\tau^2)$ 乘原三次因子产生，在该环带其 **实部** 为 $O_{C^1}(\tau^3)$。故同一非零下界适用于校准后的真实源。这三条精确配对涉及具有全空间辐射尾的运动切向量；已知的冻结传播定理作用在静态谱子空间，还需要另行证明运动时的后向传播及非线性吸收。


## 附录　相位方向截断的临界阶与外区自由边值

设 $U$ 为二次集中全空间场，$R=\sqrt s$，$b=2/(3s)$，$\mathcal F_b(U)=iU_s+\Delta U+N(U)+ib\Lambda U$。写 $\mathcal L_U$ 为其对场变量的完整实线性微分。对真实 Hartree 非线性和任意实值乘数 $g$，由四次密度的相位微分为零，
$$
DN(U)[igU]=igN(U).
$$
这条等式在含辐射的整个空间成立。固定平滑径向 $\chi$，在 $[0,1]$ 等于一、在 $[2,\infty)$ 等于零。令 $\Psi=i\chi(r/R)U$，则
$$
 \mathcal L_U\Psi=i\chi_R\mathcal F_b(U)+i\bigl(2\nabla\chi_R\cdot\nabla U+U\Delta\chi_R\bigr)
     -(\partial_s\chi_R+b\,y\cdot\nabla\chi_R)U.
$$
在 $r\sim R$ 有 $|\partial_r^jU|\lesssim R^{-1-j}$，$0\le j\le2$，由 $mR\to0$、$bR^2=2/3$、$\ell R\to0$ 及显式 $Y$ 得到。壳上两个截断项的 $\dot H^1$ 界均为 $O(R^{-5/2})=O(s^{-5/4})$。$\chi_R$ 在 $\dot H^1$ 上一致有界，第一项比该阶小。另有 $\|\Psi-iW\|_{\dot H^1}=O(s^{-1/4})$，由 $W$ 的截断尾部及壳内 $Y=O(b\langle r\rangle)$ 等界得到。固定物理环带的校准在该壳不改变场。

对任意这样的固定 $\chi$，截断损失亦有同阶下界。置 $u=r/R$，则在 $1\le u\le2$ 上
$$
 R U(s,Ru)\to G(u)=u^{-1}+iu/6\quad\text{于 } C^2.
$$
实单极项 $Rm$ 趋零，二阶项再带因子 $m$ 与对数。用于估计二阶导数的 $X,T_2$ 可直接用它们的径向方程和尾界。$b\chi_RJ$ 的缩放范数在该环趋零，$\sqrt\ell\, h(\ell Ru)$ 的线性核给出 $iu/6$，曲率项为 $O(\ell^{5/2}R^3)=o(1)$。因此上式中两个截断项乘 $R^3$ 后在壳上 $C^1$ 收敛到
$$
 K(u)=i\bigl(2\chi' G'+(\chi''+2\chi'/u)G\bigr)-(u/6)\chi'G .
$$
若 $\nabla K=0$，则 $K$ 在壳边界取零，继而恒为零。因为 $G$ 在壳内不为零，$K=0$ 给 $\chi'$ 一个齐次一阶线性方程，起点值 $\chi'(1)=0$ 迫使恒零，与转接矛盾。因此 $\|\mathcal L_U\Psi\|_{\dot H^1}\asymp_\chi s^{-5/4}$。这恰位于已知冻结中心绝对 Duhamel 积分的临界阶。该下界专指这种固定自相似截断的具体列。

### 在自由模型中剔除辐射的代价

物理径向 $\psi=ru$ 的自由方程为 $\psi_{rr}-i\psi_\tau=0$。对由核心变化引入的库仑尾取 $\psi=\tau f(r/\sqrt\tau)$、$f(0)=1$。则
$$
f''+iz f'/2-if=0.
$$
若取 $f'(0)=0$，唯一解为 $p(z)=1+iz^2/2$，物理终端外场为 $ir/2$。若要求 $f(z)=o(z^2)$ 于无穷，从而固定正物理半径趋于零，则唯一解为
$$
f(z)=p(z)\,\frac{\int_z^\infty e^{-iy^2/4}p(y)^{-2}\,dy}{\int_0^\infty e^{-iy^2/4}p(y)^{-2}\,dy} .
$$
这是降阶公式；一次分部积分给尾积分 $O(z^{-5})$。沿射线 $y=e^{-i\pi/4}x$ 变形，分母等于 $e^{-i\pi/4}\int_0^\infty e^{-x^2/4}(1+x^2/2)^{-2}dx$。扇形内无极点且四次分母使圆弧消失。由 $[x e^{-x^2/4}/(1+x^2/2)]'=e^{-x^2/4}[2/(1+x^2/2)^2-1]$，分母为 $e^{-i\pi/4}\sqrt\pi/2$。所以
$$
f'(0)=-2e^{i\pi/4}/\sqrt\pi\ne0 .
$$
剔除该自由分支的终端尾会迫使内展开多出物理复常数 $f'(0)\sqrt\tau$，对应泡坐标 $O(s^{-1/2})$。这只约束此特定自相似自由模型；完整非局部方程的空间系数和后向生成元仍须处理。


## 附录　精确一泡解的全空间负阶终端导数

令 $u$ 为原三维 Hartree 方程的有限质量能量解，直到有限端点 $T$，设 $\|u(t)-B(t)-z\|_{\dot H^1}\to0$，其中 $B(t)=e^{i\theta(t)} W_{\ell(t)}$，$\ell(t)\to0$，$z\in\dot H^1$。则 $u(t)$ 在 $L^2$ 中有强极限 $z$，质量满足 $M(z)=M(u)$。并且
$$
 \|u_t(t)-i(\Delta z+N(z))\|_{\dot H^{-1}}\longrightarrow0,\qquad
 \|u(T-\tau)-z+i\tau(\Delta z+N(z))\|_{\dot H^{-1}}=o(\tau),\qquad
 \|u(T-\tau)-z\|_2=o(\sqrt\tau).
$$
负一阶范数用于时间差，不要求静态终端剖面本身属于齐次负一阶空间。对于 $z=ih$，二阶式为 $u(T-\tau)=ih+\tau D+o_{\dot H^{-1}}(\tau)$。

**证明。** 方程与能量范数有界给 $\sup_t\|u_t\|_{\dot H^{-1}}<\infty$，因为 $N:\dot H^1\to L^{6/5}$ 在能量球上 Lipschitz。故 $\|u(t)-u(t')\|_2^2\lesssim |t-t'|$ 由齐次 Sobolev 插值成立。$L^2$ 极限存在，在分布意义 $B(t)\rightharpoonup0$，遂得极限是 $z$。

非局部非线性去耦满足
$$
 \|N(B+z)-N(B)-N(z)\|_{6/5}=o(1).
$$
用 $\dot H^1$ 中稠密的、支于固定正环带上的光滑 $z$ 作一致逼近，只需证明该情形。在其支集 $B,\nabla B=O(\sqrt\ell)$，所有四次密度的混合项 $e=|B+z|^4-|B|^4-|z|^4$ 均在 $L^{3/2}$ 中趋零，故 $P(e)\to0$ 于 $L^3$。三次因子的混合项在 $L^2$ 中趋零。仅余 $P(|B|^4)|z|^2z$ 与 $P(|z|^4)|B|^2B$。第一项由 $P(|B|^4)=3\ell/(r^2+\ell^2)$ 在正环带趋零；第二项由 $\|P(|z|^4)\|_\infty\lesssim_z1$、$\||B|^3\|_{6/5}=O(\ell)$ 得出。相位任意。$\Delta B+N(B)=0$，故方程给第一式。沿时间积分，利用已知的 $L^2$ 极限辨认分布，得第二式。设 $L_0=i(\Delta z+N(z))\in\dot H^{-1}$，给定 $\epsilon>0$ 取 $g\in C_c^\infty$ 使 $\|L_0-g\|_{\dot H^{-1}}<\epsilon$。对 $u(T-\tau)-z+\tau g$ 用齐次插值及一致能量界，得其 $L^2$ 范数至多 $C(\tau\epsilon+o(\tau))^{1/2}$，且 $\|\tau g\|_2=o(\sqrt\tau)$。令 $\epsilon\downarrow0$ 完成。

尤其是有限质量的非平凡精确解不能只有浓缩泡而全无终端余项。此结论使用强的一泡能量分解，给的是精确解所必须满足的全空间条件。


还可直接从同一结论读出集中长度的必要条件 $\ell(t)=o(\sqrt{T-t})$。事实上，在 $B(0,\ell)$ 内，泡的局部 $L^2$ 范数为 $c_W\ell$，其中 $c_W=\|W\|_{L^2(B(0,1))}>0$。该球中能量分解余项的 $L^2$ 范数至多 $C\ell\|u-B-z\|_{\dot H^1}=o(\ell)$。因此 $\|u-z\|_2\ge(c_W-o(1))\ell$。这个必要条件允许本文所选的二次长度。
