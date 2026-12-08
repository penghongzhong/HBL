# 固定二次集中尺度的自相似环带估计

取剩余物理时间 $\tau=T-t$，$\lambda=\tau^{-2}$，$s=\tau^{-3}/3$。以下构造一条近似场，并在选定的自相似环上估计**该全局近似场的真实 Hartree 残差**。外环过渡产生的其他残差未包含在此估计里。本节的符号 $P[F]=\kappa_H(|x|^{-2}*F)$ 含原方程耦合常数，泡 $W_\lambda(r)=\tau/(r^2+\tau^4)^{1/2}$ 满足 $P[W_\lambda^4]=3\tau^2/(r^2+\tau^4)$。

## 精确的两个局部方程

对径向复场写 $\psi=ru$，并令 $D=\partial_{rr}-i\partial_\tau$。对 $r>0$ 有 $D(ru)=r(\Delta u+i\partial_tu)$。取
$$
U_0=\frac{\tau}{r}+i\frac r2,\qquad
S=r|U_0|^2U_0=\frac{\tau^3}{r^2}+\frac{\tau r^2}{4}
                 +i\left(\frac{\tau^2}{2}+\frac{r^4}{8}\right).
$$
则 $D(rU_0)=0$。取
$$
B=\tau^3\log r+i\tau^2r^2\left(\frac32\log r-\frac52\right)
    +\tau r^4\left(-\frac14\log r+\frac{13}{24}\right)
    +ir^6\left(-\frac1{120}\log r+\frac{61}{3600}\right).
$$
逐项求导即得 $DB=-S$。因此 $U_1=U_0+c B/r$ 精确消掉冻结常势 $c$ 作用于 $U_0$ 的首个三次项。

## 由同一终端辐射确定常势

选光滑实径向截断 $0\le\chi\le1$，在 $[0,1]$ 等于 $1$，在 $[2,\infty)$ 为零。定义实函数
$$
f_{c,\delta}(r)=\chi(r/\delta)\left[\frac r2+
c r^5\left(\frac{61}{3600}-\frac{\log r}{120}\right)\right].
$$
$i f_{c,\delta}$ 为 $U_1(0,r)$ 的截断。其径向 cusp $r$ 属于三维 $\dot H^1\cap\dot H^2$ 的局部类，因为二阶导数为 $O(r^{-1})$。令
$$
m(c)=4\pi\kappa_H\int_0^\infty f_{c,\delta}(r)^4\,dr.
$$
对 $0\le c\le1$、充分小的 $\delta$，括号在 $0<r<2\delta$ 与 $r$ 等价，故 $m(c)\asymp\delta^5$，且 $|m'(c)|\le C\delta^9(1+|\log\delta|)$。于是 $m$ 在 $[0,1]$ 上有唯一不动点 $c=c_\delta>0$。下文固定此 $c$ 并简记 $f=f_{c,\delta}$，从而 $P[f^4](0)=c$。

## 全局场与真实卷积

选 $\theta\in C_c^\infty((1/2,3))$，使其在 $[3/4,9/4]$ 等于 $1$。设
$$
U_{\rm ref}=W_\lambda+i f,\qquad
U=U_{\rm ref}+\theta(r/\sqrt\tau)(U_1-U_{\rm ref}).
$$
固定 $\delta>0$，令 $3\sqrt\tau<\delta$。对 $j=0,1,2$，在 $r\asymp\sqrt\tau$ 有
$$
|\nabla^j U_0|+|\nabla^j U_{\rm ref}|\lesssim\tau^{(1-j)/2},
\qquad |\nabla^j(U-U_{\rm ref})|+|\nabla^j(U_1-U_0)|
 \lesssim_\delta\tau^{(5-j)/2}(1+|\log\tau|).
$$
这些式子由显式 $B$、$f$ 与 $W_\lambda-\tau/r=O(\tau^5/r^3)$ 的微分导出。把 $|U|^4$ 分为 $W_\lambda^4+f^4+2W_\lambda^2 f^2+E$。$E$ 支于 $r\asymp\sqrt\tau$，其 $j$ 阶导数为 $O(\tau^{4-j/2}(1+|\log\tau|))$。

在目标环 $\sqrt\tau\le r\le2\sqrt\tau$，有
$$
|\nabla^j(P[|U|^4]-c)|\lesssim_\delta \tau^{1-j/2},\qquad j=0,1,2.
$$
逐项证法如下。

- 泡自势由精确公式给出上述大小。$f^4\in C_c^2(\mathbb R^3)$，其势的二阶导数可作用在 $f^4$ 上，并由核局部可积性一致控制。径向性给出中心梯度为零。使用 $P[f^4](0)=c$ 后，零阶与一阶差分别为 $O(r^2)$ 和 $O(r)$。
- 混合密度可写成 $\tau^2 [r^2/(r^2+\tau^4)]\,2(f/r)^2$。对 $0<|y|<2\delta$，其 $j$ 阶导数有界于 $C_\delta\tau^2|y|^{-j}$，并且支集紧。把 $j$ 阶导数移到该密度上。对观测点 $|x|=r$，在 $|y|<r/2$、$r/2<|y|<2r$、$2r<|y|<2\delta$ 分割积分可得
$$\int_{|y|<2\delta}\frac{|y|^{-j}}{|x-y|^2}dy
\lesssim_\delta\begin{cases}
1 &j=0,\\1+|\log r| &j=1,\\r^{-1}&j=2.
\end{cases}$$
中心处的分部积分成立，因为一阶、二阶导数上界分别为 $O(|y|^{-1})$ 和 $O(|y|^{-2})$，并且该场在每个固定 $\tau>0$ 的中心实际上具有 $C^2$ 延拓。
- 对 $E$ 亦可将导数移到源上。局部球 $|y|<3\sqrt\tau$ 中核的积分 $O(\sqrt\tau)$，故其贡献至多 $O(\tau^{9/2-j/2}(1+|\log\tau|))$。

## 残差的两个强空间阶

在 $3\sqrt\tau/4<r<9\sqrt\tau/4$ 有 $U=U_1$。原方程的物理残差在其中严格等于
$$
F=(P[|U|^4]-c)|U_1|^2U_1+c\big(|U_1|^2U_1-|U_0|^2U_0\big).
$$
沿用前述卷积界到此略大环（比较常数改变），三次多项式的微分乘积估计给出
$$
|\nabla^j F|\lesssim_\delta\tau^{5/2-j/2},\quad j=0,1,2.
$$
其中第二项比第一项多一个 $\tau(1+|\log\tau|)$，所以主估计无对数损失。任选固定 $\zeta\in C_c^\infty((3/4,9/4))$ 在 $[1,2]$ 上等于 $1$。局部化的泡变量源为
$$
E_{\rm shell}(s,R)=\lambda^{-5/2}\zeta(R/(\lambda\sqrt\tau))F(t,R/\lambda).
$$
截断导数贡献亦满足上式的尺度。故
$$
\|E_{\rm shell}\|_{\dot H^1}\lesssim_\delta \tau^{27/4}=C s^{-9/4},\qquad
\|E_{\rm shell}\|_{\dot H^2}\lesssim_\delta \tau^{33/4}=C s^{-11/4}.
$$
插值还给出 $\|E_{\rm shell}\|_{\dot H^{25/16}}\lesssim_\delta s^{-81/32}$。此处对自适应半径的截断作用在残差，而非对截断场重新施加方程。$U$ 自身的过渡区 $\nabla\theta$、$\partial_\tau\theta$、其余的核心与外辐射区域，以及非线性演化仍须另行证明。上述推导并未给出真实爆破解。
## 延伸到整个 $r\ge\sqrt\tau$ 外区

仍固定上文自洽解 $c=c_\delta$ 及终端辐射 $if$。本节给出同一局部首项的一种**重新定义的全空间近似场**，在外区用有限的物理时间 Taylor 系数替换前一构造。记 $L=1+|\log r|$，$g=O_k(r^m L^p)$ 表示最多 $k$ 阶空间导数依次为 $O(r^{m-j}L^p)$。外场的时间展开系数 $f,d,h,j$ 定义在 $r>0$，均在 $r>2\delta$ 消失：
$$
P_0=P[f^4],\quad d=\Delta f+P_0 f^3,\quad
h=-\tfrac12(\Delta d+P_0f^2d),\qquad G=2 f^2d^2+4 f^3h ,
$$
$$
P_2=3/r^2+P[G],\qquad j=\tfrac13[\Delta h+P_0(3 f^2h+f d^2)+P_2 f^3],
\qquad V=if+\tau d+i\tau^2h+\tau^3j .
$$
其中 $P_0,P_2,P[G]$ 为全空间势，本身没有紧支要求。$3/r^2$ 来自泡的精确 Riesz 势 $3\tau^2/(r^2+\tau^4)$ 的外区展开。即使辐射支集很小也须保留这一项。

**系数与自相似环的匹配。** 写 $U_1= i f+\tau\widehat d+i\tau^2\widehat h+\tau^3\widehat j$ 于 $0<r<\delta$。由显式 $B$，
$$
\widehat d=r^{-1}+c r^3(13/24-\log r/4),\quad
\widehat h=c r(3\log r/2-5/2),\qquad \widehat j=c\log r/r.
$$
前文的 $DB=-S$ 分别给出
$$
\widehat d=\Delta f+c(r/2)^3,\quad
\widehat h=-(\Delta\widehat d+c(r/2)^2/r)/2,\quad
\widehat j=(\Delta\widehat h+c(r/2)/r^2)/3,\quad
\Delta\widehat j=-c/r^3 .
$$
$P_0-c=O_8(r^2)$。事实上 $f^4= r^4/16+O_8(r^8L^4)$，$f^4$ 是全空间紧支 $C^7$ 函数，第八阶弱导数为对数可积奇性。移导到密度，$P[D^8 f^4]$ 仍局部一致有界。径向性使一次导数在原点消失。类似地 $G=1/2+O_4(r^4L^p)$，故 $P[G]=O_4(1)$（该处 $O_4(1)$ 允许导数按 $r^{-j}$ 放大）。用以上四个系数等式逐项作差，得到
$$
d-\widehat d=O_8(r^5),\qquad h-\widehat h=O_6(r^3),\qquad j-\widehat j=O_4(r).
$$
第一式来自 $(P_0-c)f^3+c(f^3-(r/2)^3)$；第二式中两项的最差阶为 $\Delta O_8(r^5)$ 和 $(P_0-c)f^2d$；第三式中最差的项为 $\Delta O_6(r^3)$、$(P_0-c)f d^2$ 与 $(3/r^2)f^3$。每步的 $L$ 只出现在至少高两个幂次的项上。在 $r\asymp\sqrt\tau$，这给出 $V-U_1=O_4(\tau^{7/2})$，此记号的第 $k$ 阶空间导数大小为 $O(\tau^{(7-k)/2})$。其 $\tau\partial_\tau$ 导数也有相同估计（先固定 $r$ 求导）。

取全局 $U_{\rm ext}$ 在 $r\le\sqrt\tau/2$ 等于 $W_\lambda+if$，随后在 $[\sqrt\tau/2,3\sqrt\tau/4]$ 平滑连接到 $U_1$，在 $[3\sqrt\tau/4,3\sqrt\tau/2]$ 等于 $U_1$，在 $[3\sqrt\tau/2,2\sqrt\tau]$ 平滑连接到 $V$，在 $r\ge2\sqrt\tau$ 等于 $V$。每个截断都由固定 $C^\infty$ 函数在 $r/\sqrt\tau$ 上取值。对充分小的 $\tau$，此场支于 $r\le 2\delta$，因为 $f,d,h,j$ 均紧支。下文在全空间精确加减原泡的四次密度，消去其远场尾部的差包含在余项 $E$ 中。

**外区的真实势展开。** 对 $\sqrt\tau\lesssim r\le 2\delta$、$k=0,1,2$，
$$
|\nabla^k(P[|U_{\rm ext}|^4]-P_0-\tau^2P_2)|
\lesssim_\delta r^{-k}\big(\tau^4(1+|\log\tau|)^C+\tau^6r^{-4}\big).
$$
可将四次密度写成 $W_\lambda^4+f^4+\tau^2G+E$，再拆 $E$。在内区 $r<\sqrt\tau/2$，直接用 $2W_\lambda^2 f^2-\tau^2G$；其绝对值至多
$$
C\left[\frac{\tau^6}{r^2+\tau^4}+\tau^2 r^4 L^C\right].
$$
在 $r\gtrsim\sqrt\tau$ 展开非负密度。$\tau^4 d^4$ 的首奇项 $\tau^4/r^4$ 被 $W_\lambda^4$ 抵消，所得差至多 $C(\tau^4 L^C+\tau^8/r^6)$。其余同阶项含有 $f^2 d j$, $f^2h^2$ 或 $f h d^2$，至多对数增长。对于更高时间项，使用 $\tau\lesssim r^2$；例如 $\tau^6 d^3j=O(\tau^4 L)$。更细的近原点阶 $f=O(r)$、$d=O(r^{-1})$、$h=O(rL)$、$j=O(r^{-1}L)$ 保证所有次数逐项有该界。两个过渡环亦有同界：用 $U_{\rm ref}$ 作比较，其余修正均为 $O(\tau^{5/2}L)$，四次差为 $O(\tau^4L)$。以上各项的 $k$ 阶导数只损失 $r^{-k}$。$|y|>2\delta$ 时 $E=-W_\lambda^4=O(\tau^4 |y|^{-4})$，尾部卷积仍收敛。

对第一项内区奇性单独估计。在 $|y|<r/2$ 把导数留在核上并用 $\int_0^{r/2} y^2/(y^2+\tau^4)\,dy\le r/2$，得 $O(\tau^6r^{-1-k})$。其他部分，离开 $x$ 的 $r/4$ 邻域时，核导数至多为 $C r^{-k}|x-y|^{-2}$；在该邻域用尺度 $r$ 上的光滑分割，将导数移到密度和分割函数。$E$ 的上述点态界和其导数界给出 $O(\tau^4 r^{-k}(1+|\log\tau|)^C+\tau^6 r^{-1-k})$。泡的精确势与 $3\tau^2/r^2$ 的差则为 $O(\tau^6 r^{-4-k})$。相加即得所述展开。

**外部残差。** 对 $r\ge2\sqrt\tau$，把 $V$ 代入 $-i\partial_\tau+\Delta+(P_0+\tau^2P_2)|V|^2$。时间阶 $0,1,2$ 由 $d,h,j$ 的定义恰好消去。$\tau^3$ 系数的实部为
$$
\Delta j+P_0(d^3+2fhd+f^2j)+P_2 f^2d=O_2(r^{-1}).
$$
这里 $\Delta(c\log r/r)=-c/r^3$ 正好抵消 $P_0d^3$ 中的 $c/r^3$；遗漏这个抵消会失去两个空间幂次。对 $k\ge4$，$\tau^k$ 系数为 $O_2(r^{5-2k})$。$P_2 V^3$ 由 $P_2=O_2(r^{-2})$ 与 $V_m=O_2(r^{1-2m})$ 得到这个阶；$P_0 V^3$ 的三个指标之和至少为 $4$，其中至少一个指标 $m\ge2$，由 $h,j$ 的实际阶获得至少三个额外幂次。于是 $\tau^k r^{5-2k}\lesssim \tau^3/r$。势展开误差乘以 $|V|^2V=O_2(r^3)$ 也至多为 $O_2(\tau^3/r)$。所有关于 $O_2$ 的比较都保留到二阶空间导数。因此真实物理残差 $F_{\mathrm ext}$ 在 $\sqrt\tau\lesssim r\le2\delta$ 的 $V$ 区满足
$$
|\nabla^k F_{\mathrm ext}|\lesssim_\delta\tau^3 r^{-1-k}\qquad(k=0,1,2).
$$
在将 $U_1$ 接到 $V$ 的过渡环，截断交换子的零阶至二阶界为 $O(\tau^{5/2-k/2})$，由 $V-U_1=O_4(\tau^{7/2})$ 及时间导数界直接得出。固定真实势 $P[|U_{\rm ext}|^4]$ 后，三次项的两场差也满足同阶界。该过渡费用已计入。$U_1$ 区使用前述自相似环证法。$r>2\delta$ 时场及残差为零。

取光滑外侧观测函数 $\zeta_{\rm out}(r/\sqrt\tau)$，支于 $r>\sqrt\tau$，在 $r>5\sqrt\tau/4$ 等于一。由于
$$
\int_{\sqrt\tau}^{2\delta} (\tau^3 r^{-1-k})^2 r^2 dr
 \lesssim_\delta \tau^6 (\sqrt\tau)^{1-2k},\quad k=1,2,
$$
此**整条外区**的源在泡空间满足与上节完全相同的三条估计：
$$
\|\lambda^{-5/2}(\zeta_{\rm out}F_{\mathrm ext})(R/\lambda)\|_{\dot H^1_R}
 \lesssim_\delta s^{-9/4},\qquad
\|\cdot\|_{\dot H^2_R}\lesssim_\delta s^{-11/4},\qquad
\|\cdot\|_{\dot H^{25/16}_R}\lesssim_\delta s^{-81/32}.
$$
这里 $\zeta_{\rm out}F_{\mathrm ext}$ 先在物理半径定义。被排除的区域为 $r\lesssim\sqrt\tau$：包括最内层与 $W_\lambda+if$ 接到 $U_1$ 的首个过渡。若用其他核心替换 $W_\lambda+if$，还必须重新核算它从内向外传递的非局部密度矩；当前定理明确使用上式中的同一全局 $U_{\rm ext}$。此整条外区估计为纸面推导，独立 Lean 复验目前只覆盖自由外方程与第一相位的匹配界。

### 对 a=1v16 终端演化的独立核对

此处的外区估计本身不产生后向 Green 算子。固定速率稿 a=1v16 第 6900–6927 行把尺度和相位阈值模归入有限维子空间，并构造全 $\mathscr X_1=(\dot H^1_{\mathrm{rad}})^2$ 上的有界不变补。按稿中的静态块分解，这一不变补不能存在。令 $A_0=J\operatorname{diag}(L_+,L_-)$，稿内的光滑径向函数 $B_1$ 满足 $L_-B_1=\Lambda W$。取 $\phi_R=\chi(r/R)B_1(r)$。由显式公式或径向微分方程，$B_1=O(r),B_1'=O(1), B_1''=O(r^{-1})$。于是
$$
L_-\phi_R-\Lambda W
=(\chi_R-1)\Lambda W-2\nabla\chi_R\cdot\nabla B_1-(\Delta\chi_R)B_1 .
$$
第一项的 $\dot H^1$ 范数是 $O(R^{-1/2})$，因为 $\Lambda W=O(1/r)$ 且 $(\Lambda W)'=O(r^{-2})$。另两项支于 $r\asymp R$ 且一阶导数 $O(R^{-2})$，因而也满足同一界。所以 $A_0(0,\phi_R)\to(\Lambda W,0)$ 于 $\mathscr X_1$。若稿内声称的有界约化成立，在其有限维块上取尺度零模坐标，再在另外各块及双曲特征模上置零，得到一个有界泛函 $\ell$，对生成元域有 $\ell A_0=0$，并且 $\ell(\Lambda W,0)=1$。对上述紧支试验列取极限即矛盾。这个检验涉及状态空间中的静态可约性；后向构造仍可考虑随时间校正的正交条件或带有明确源项的中心演化。
