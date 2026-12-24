import WPFormalization.Analysis.Painleve.GIKM.ActualNormalizedAiryInfinity
import WPFormalization.Analysis.Painleve.CCH.ActualOriginalAngularBridge
import WPFormalization.Analysis.Painleve.CCH.ActualSchwarzEndpointRates
import WPFormalization.Analysis.Painleve.CCH.ActualSchwarzEndpointInverseRates
import WPFormalization.Analysis.Painleve.CCH.ActualOriginalLongerBlock
import WPFormalization.Analysis.Painleve.CCH.NativeCirclePicardFuchs
import WPFormalization.Analysis.Painleve.CCH.NativeCircleZeroValue
import WPFormalization.Analysis.Painleve.CCH.NativeEllipticRealTail
import WPFormalization.Analysis.Painleve.CCH.NativeCirclePeriod
import WPFormalization.Analysis.Painleve.GIKM.BorelNonlinearTrace
import WPFormalization.Analysis.Painleve.CCH.NativeNormalFullAsymptotic
import VersoBlueprint
import WPFormalization.Analysis.Painleve.GlobalExtension
import WPFormalization.Analysis.Painleve.GlobalCauchyUniqueness
import WPFormalization.Analysis.Painleve.ReturningSectionEnergy
import WPFormalization.Analysis.Painleve.FiniteLiftEnergy
import WPFormalization.Analysis.Painleve.ActualThresholdPassage
import WPFormalization.Analysis.Painleve.MirrorUnionExtension
import WPFormalization.Analysis.Painleve.Borel.NativeFormalCoefficients
import WPFormalization.Analysis.Painleve.PainleveMeromorphicPoleOrder
import WPFormalization.Analysis.Painleve.PainleveValueContinuation
import WPFormalization.External.AsymptoticFirstOrder
open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-PAINLEVE-IDENTITIES · Exact conditional identifications" =>

The fixed rational zero-instanton recurrence, its action and Stokes normalization are unchanged. The original leading estimate and first correction now reduce to the existing GIKM analytic input PI-CONTOUR; this input remains unproved. The numerical INT-KDV proof is now complete; actual geometric Psi realization remains separate.

:::theorem "s2:painleve:iz" (lean := "WP.itzykson_zuber_from_kdv, WP.External.itzykson_zuber") (uses := "s2:dvv:kdv")
The original Itzykson-Zuber coefficient identity keeps every numerical PsiTheory and genus at least two, with unchanged action and recurrence normalization. Its KdV dependency is now proved, so complete current proof/type closure auditing can upgrade PI-IZ to direct completion. This does not construct intersection geometry.
:::

:::theorem "s2:painleve:leading-open" (lean := "WP.External.painleve_leading_error, WP.External.painleve_leading")
The exact original normalized leading O(1/g) estimate and its limit are reduced to the existing GIKM existence root PI-CONTOUR, with the original action and Stokes normalization. Both the parent PI-LEADING and its fixed leading-error child receive complete conditional reductions after fresh audit. The historic parent-to-child reduction is retained as inactive history when its direct remaining-root mapping is replaced.
:::

:::theorem "s2:painleve:first-correction" (lean := "WP.Analysis.painleve_first_correction_error_of_leading, WP.External.painleve_first_correction_error") (uses := "s2:painleve:leading-open")
The already proved exact first-correction recurrence argument composes with the new leading reduction. All three original PI-LEADING fields therefore remain conditional only on the original GIKM root; no new Stokes premise is introduced. This does not prove GIKM itself or uniform growing-order asymptotics.
:::



:::theorem "s2:painleve:local-solution" (lean := "WP.Analysis.PainleveLocal.exists_analytic_solution, WP.Analysis.PainleveLocal.solution_ode, WP.Analysis.PainleveLocal.solution_unique")
For every complex center and two arbitrary initial values, an actual convergent series solves the original normalized Painleve-I equation on an explicit positive-radius disk. Analytic solutions with the same initial data are locally unique; no analytic-solution existence premise is added.
:::

:::theorem "s2:painleve:bounded-continuation" (lean := "WP.Analysis.PainleveLocal.exists_union_extension_of_locally_bounded_value, WP.Analysis.PainleveLocal.values_unbounded_of_no_extension") (uses := "s2:painleve:local-solution")
On an arbitrary open real-convex domain, a local bound only on the solution value near any closure point yields a derived derivative bound and a genuine analytic extension to the union with a disk. All overlaps agree. Failure of extension gives local value unboundedness, not pole classification.
:::

:::theorem "s2:painleve:local-poles" (lean := "WP.Analysis.PainlevePole.exists_meromorphic_pole_solution, WP.Analysis.PainlevePole.solution_order, WP.Analysis.PainlevePole.solution_leading_limit, WP.Analysis.PainlevePole.meromorphic_pole_order") (uses := "s2:painleve:local-solution")
Every complex pole position and free Laurent coefficient give an actual convergent solution with unit double-pole leading term and order -2. The general pole-order theorem explicitly assumes existing meromorphicity. No global Painleve property, sector continuation, CCH, GIKM, Stokes or Laplace data are constructed.
:::

:::theorem "s2:r7:borel-native-germ" (lean := "WP.Analysis.PainleveBorel.H_hasFPowerSeriesOnBall, WP.Analysis.PainleveBorel.H_coefficient, WP.Analysis.PainleveBorel.H_initial_coefficients, WP.Analysis.PainleveBorel.nativeCoefficient_recursion, WP.Analysis.PainleveBorel.borelCoefficient_five, WP.Analysis.PainleveBorel.H_borel_equation, WP.Analysis.PainleveBorel.borelSeries_radius_eq_one")
按原 native PI 归一化递推构造实际有理系数与复幂级数和 H，证明真正 HasFPowerSeries、所有 Taylor/native 系数及精确收敛半径1。由真实 Bochner line/interval integral 与 beta/factorial 恒等式证明原 Eq6 导出的完整加权 Borel 卷积方程，保留权 s、阶数平移及196/1875常数。低阶独立核对排除原文 Eq64 排印递推的错误权重，不能将印错的式子当形式目标。

只 actual native germ 与正确原 ODE 的卷积识别，不单独提供全 slit/ray/Laplace/Stokes/CCH。coefficientTable.\_unsafe\_rec 仅 compiler runtime，全部数学 closure 必须排除。
:::


:::theorem "s2:r7:borel-slit-ray" (lean := "WP.Analysis.PainleveBorel.slitBorelH, WP.Analysis.PainleveBorel.slitBorelH_analytic, WP.Analysis.PainleveBorel.slitBorelH_eq_H, WP.Analysis.PainleveBorel.slitBorelH_coefficient, WP.Analysis.PainleveBorel.slitBorelH_nativeVolterra_equation, WP.Analysis.PainleveBorel.slitBorelH_fixed_ray_L1")
在原 borelSlit=\{p | p.im≠0 or |p.re|<1\} 上，以真实连续函数 Banach contraction 和非加权 holomorphic iterates 构造同一 slitBorelH，证明所有实际 convex patches 由真实 local uniqueness 相容，完整 slit 解析性、与原 H 在整个 unit disk 相等、全部系数以及原实际 Volterra integral equation。对每个原实角 0<|phi|<π/2（两符号且无远离0限制），构造允许依该角变化的正权 b、U，证明同一 slitBorelH 在原 ray 的真实全 Ioi0 Lebesgue weighted L¹/integral 原字段。

无角度趋 Stokes ray 的统一常数；未证明1处 normalized square-root singularity、全部 NativeSmall 参数/anti-Stokes 极限、off-ray Laplace 表示或完整 CCHData。
:::


:::theorem "s2:r7:pi-mirror-local-continuation" (lean := "WP.Analysis.ComplexPicard.exists_analytic_solution, WP.Analysis.PainleveMirror.exists_uniform_meromorphic_disk, WP.Analysis.PainleveMirror.exists_scaled_initial_data, WP.Analysis.PainleveMirror.exists_normal_form_disk_of_scaled_energy, WP.Analysis.PainleveMirror.exists_uniform_union_extension, WP.Analysis.PainleveMirror.exists_uniform_union_extension_of_path_energy, WP.Analysis.MeromorphicContinuation.canonical_pi_representative, WP.Analysis.MeromorphicContinuation.glue_from_common_germ")
对原 PI 构造实际 theta/xi mirror 变换及真实复 Banach Picard 解，保留任意原 Cauchy 值 a,v 和正确 energy=v²−4a³+12za，允许负实 a 的真实±theta选择。在明确非负 B,E、足够小正 s、|a|=s⁻²及 energy-scaled 界下构造同一原 PI 的规范亚纯 4s disk，保留两个初值和原 germ，每个3s圆周点由实际 |T|>1 证明 AnalyticAt 且模严格下降。以 Mathlib canonical meromorphic normal form 的真实 connected identity 与 if-glue，在任意原 open real-convex D 上延拓到 D∪ball p(4s)，逐点保留全部旧值包括 pole，并在 analytic locus 满足原 ODE；规范化仅承诺保留原 analytic germs。

旧域 open/real-convex 和 energy hypotheses 明确保留；不是任意非凸多圆域递归延拓、实际路径/monodromy、global meromorphic Painleve、sector 或 GIKM/CCH。两个 inherited runtime partial 仅 standalone，不得进入数学 closure。
:::


:::theorem "s2:r7:pi-germ-space" (lean := "WP.Analysis.PainleveGerms.SolutionGerm.point_isLocalHomeomorph, WP.Analysis.PainleveGerms.SolutionGerm.point_isSeparatedMap, WP.Analysis.PainleveGerms.SolutionGerm.point_surjective, WP.Analysis.PainleveGerms.SolutionGerm.finiteData_ne_poleData, WP.Analysis.PainleveGerms.SolutionGerm.lift_unique, WP.Analysis.PainleveGerms.SolutionGerm.homotopy_lifts_same_endpoint, WP.Analysis.PainleveGerms.SolutionGerm.hasDerivWithinAt_energy_comp, WP.Analysis.PainleveGerms.SolutionGerm.energy_bound, WP.Analysis.PainleveGerms.SolutionGerm.slope_square_bound")
以原 PI 规范亚纯代表的真实 Filter.Germ 构造 solution-germ 空间与实际局部 representative sections 生成的 topology；证明 point map 是 surjective、separated local homeomorphism，实际 finite Cauchy germs 与 pole germs不同。原 point map 下已有的连续 lifts 唯一；对于给定 homotopy lifts 证明 endpoint 一致。只在真实 regular locus 上证明实际 value/slope 连续与路径 chain rule，得原 energy=v²−4u³+12zu 的真实导数12u\*z′及明确 bounded-value/speed 的能量与 slope bounds。

已有 lifts 的唯一性不是一般路径存在性，surjective local homeomorphism 不是自动 covering；pole 的 totalized value不当作 regular。无 global Painleve/monodromy/GIKM。
:::


:::theorem "s2:r7:pi-first-hit-line" (lean := "WP.Analysis.PainleveCutoff.exists_cutoff_trajectory, WP.Analysis.PainleveCutoff.cutoff_inactive_of_value_bound, WP.Analysis.PainleveCutoff.exists_original_trajectory_until_value_threshold, WP.Analysis.PainleveCutoff.line_solution_unique_on_Icc, WP.Analysis.PainleveCutoff.stateGerm_continuousOn, WP.Analysis.PainleveCutoff.exists_regular_line_lift_until_value_threshold")
对任意真实 PI regular germ g、有限 T≥0、任意复方向 d、阈值 A>‖value g‖，从真实 globally Lipschitz cutoff Picard 轨迹构造原 ODE 的实际解，内部由 energy bound推出 cutoff inactive，不预设 slope bound。证明在某τ∈\[0,T\]上真实连续 regular solution-germ lift 的初值精确为g、投影精确为g.point+td，value在\[0,τ\]≤A且\[0,τ)严格<A，τ=T或末值=A，保留原12A‖d‖t能量界。T=0、d=0及闭区间端点均包含，原未cutoff ODE 的闭区间正反向唯一性得到实际 analytic germ 识别。

只 endpoint-or-first-value-threshold 的真实有限直线 continuation；不是 arbitrary finite detours、整条线全程、任意路径/覆盖或全局亚纯延拓。
:::


:::theorem "s2:r7:borel-rotated-laplace" (lean := "WP.Analysis.PainleveBorel.nativeLaplace_eq_original, WP.Analysis.PainleveBorel.nativeLaplace_analytic, WP.Analysis.PainleveBorel.nativeLaplace_ode, WP.Analysis.PainleveBorel.nativeLaplace_fourth_order_bound, WP.Analysis.PainleveBorel.laplaceAlong_real_fourth_order, WP.Analysis.PainleveBorel.nativeLaplace_eqOn_overlap, WP.Analysis.PainleveBorel.gluedNativeLaplace_eq_on_ray, WP.Analysis.PainleveBorel.gluedNativeLaplace_analytic, WP.Analysis.PainleveBorel.gluedNativeLaplace_ode")
对原 slitBorelH 和每条非实单位方向，以实际 Bochner Laplace integral在其严格收敛 half-plane上证明解析、真实一二阶导数及原 native ODE；Fubini/卷积/weighted primitive 保留真实ray factors、−h′/x与392/625系数。原Taylor消失到二阶给实际fixed-ray四阶衰减。用真实 holomorphic segment integral及closing edge趋0证明同侧方向旋转，identity theorem扩大为整个原 half-plane overlap相等，再在实际open union上choice-independent粘合，并证明该union上的解析与原逐点ODE。

严格原 half-plane/open union是定义域结论；默认零延拓在x=1/2不满足原ODE，不是完整 NativeSmall。无全 NativeSmall 参数分类、1处 normalized square-root singularity 或 CCH/GIKM。
:::


:::theorem "s2:r7:borel-exterior-decay" (lean := "WP.Analysis.PainleveBorel.nativeDomain_subset_laplaceUnion, WP.Analysis.PainleveBorel.gluedNativeLaplace_native_analytic, WP.Analysis.PainleveBorel.gluedNativeLaplace_native_right_decay, WP.Analysis.PainleveBorel.gluedNativeLaplace_native_exterior_ode, WP.Analysis.PainleveBorel.gluedNativeLaplace_original_ray, WP.Analysis.PainleveBorel.gluedNativeLaplace_antiStokes_limit")
对同一canonical gluedNativeLaplace在两个原Side上，证明原 NativeSmall.analytic 与 right\_decay 的完整分量量词范围（包括闭sector角端点和统一常数），以及原native exterior域纳入实际Laplace union、该域上原ODE和原laplaceAlong逐固定角的准确表示。对原CCH parameter\_limit中的同一sqrt(x)\*exp(x)\*h(x)表达式，在两条原signed anti-Stokes ray上用实际phase、principal sqrt与uniform cone bound证明趋0；只关于此实际函数，不引入任意NativeSmall假设。

该默认零延拓明确不是任何一侧的完整 NativeSmall；缺少inner continuation及原全analytic-locus ODE，不证明任意NativeSmall的parameter分类，也未识别一个已实现CCHData.parameter。原1处奇性、完整 CCHData/GIKMData 仍open。
:::


:::theorem "s2:r9:pi-finite-returning-lifts" (lean := "WP.Analysis.PainleveGerms.SolutionGerm.exists_uniform_returning_section_with_energy, WP.Analysis.PainleveGerms.SolutionGerm.finite_regular_pieces_energy_bound, WP.Analysis.PainleveGerms.SolutionGerm.exists_uniform_threshold_passage, WP.Analysis.PainleveGerms.SolutionGerm.appendLineLift_continuousOn, WP.Analysis.PainleveGerms.SolutionGerm.sections_eq_on_preconnected_overlap, WP.Analysis.PainleveGerms.SolutionGerm.exists_initial_threshold_distance")
在原实际PI solution-germ空间上，由有界基点、真实能量上界与足够小正阈值尺度s，构造半径4s的真实连续meromorphic解芽section，在半径3s圈上regular且回到阈值之下，并保持沿真实圈路的12·s⁻²能量估计。证明现有有限regular pieces的能量拼接、两实际line lift的连续拼接、preconnected重叠section相等，以及沿单位方向前进3s的实际threshold passage和首次高阈值的正距离余量。

有限piece/lift/section兼容等正常前提逐字保留；不声称每条路径均已有lift、不声称threshold迭代终止、终点额外能量界或global meromorphic continuation。域外默认值不承担解析/ODE性质。
:::


:::theorem "s2:r9:hu-yan-finite-detour" (lean := "WP.Analysis.HuYanDetour.exists_finite_indexed_detour, WP.Analysis.HuYanDetour.finite_detour_piece_kinematics")
对真实Fin n有序实圆心、r>0、L≥0、第一圆心距起点至少r、圆心≤L且相邻间距严格大于r，显式构造2n+1条真实线段/圆弧Piece；证明端点从0到finiteEndpoint、相邻精确拼接、每piece实际位置标签、所有点避开所有半径r开盘，以及真实piece cost总和≤πL和各piece的实际导数/常速性质，覆盖n=0。

保留原finiteEndpoint=max(L,lastCenter+r)（空family为L）和全部spacing前提。这里只构造几何finite chain；不把它当作已具有compatible PI germ lifts/全局能量或threshold iteration终止。
:::


:::theorem "s2:r9:borel-local-differential" (lean := "WP.Analysis.PainleveBorel.slitBorelH_regularSingular_equation, WP.Analysis.PainleveBorel.nativeBorelLocalForcing_analytic, WP.Analysis.PainleveBorel.slitBorelH_localVolterra_on_slit, WP.Analysis.PainleveBorel.nativeBorelPrimitiveQ_equation, WP.Analysis.PainleveBorel.nativeBorelLocalQ_euler_equation")
对既有同一slitBorelH，从真实segment convolution保留endpoint项推得原native regular-singular方程、穿过p=1解析的central forcing和整个原slit-ball两岸上的精确local Volterra式；构造从1/2出发的真实primitive Q、证明Q′=H，并在z=1-p下得到精确zQ′−Q/2 Euler主部及原−zQ/2修正和2−z analytic unit。

H/Q等式仍排除原cut与p=1；forcing穿过p=1解析是另一个已证事实。保留原native forcing归一化与卷积系数，未给same-H平方根local\_form、α(1)=1、analyticpair fixed point或完整CCH。
:::


:::theorem "s2:r9:borel-half-euler-inverse" (lean := "WP.Analysis.PainleveBorel.halfEulerInverse_equation, WP.Analysis.PainleveBorel.halfEulerInverse_continuousOn_closedBall, WP.Analysis.PainleveBorel.halfEulerInverse_norm_le_closedBall, WP.Analysis.PainleveBorel.halfEulerInverse_lipschitz_closedBall")
由真实Bochner积分E f(z)=−2f(0)+2z∫₀¹dslope f 0(t²z)dt构造解析右逆，在含0的开凸域证明z(Ef)′−Ef/2=f且包含0；对正半径、开盘内解析且闭盘连续的输入，证明E的真实闭盘连续性、半径无关6倍uniform norm界及6倍difference Lipschitz界。

闭盘边界只要求连续，未宣称跨边界解析或边界微分方程；不把真实右逆当作已构造local analyticpair contraction/fixed point或原CCH local\_form。
:::


:::theorem "s2:r10:pi-actual-detour-energy" (lean := "WP.Analysis.PainleveGerms.SolutionGerm.lineDiskAssignment_eq_section, WP.Analysis.PainleveGerms.SolutionGerm.lineDiskAssignment_eq_line, WP.Analysis.PainleveGerms.SolutionGerm.actual_detour_piece_lift, WP.Analysis.PainleveGerms.SolutionGerm.actual_line_energy_bound_of_disks, WP.Analysis.PainleveGerms.SolutionGerm.actual_line_energy_bound_of_total_disks")
对原真实有限线段解芽lift及同一有序有限圆盘族，证明anchored section重叠相容并构造共同实际germ assignment，使真实带标签线段/圆弧piece均有实际连续regular lift；在单位方向、0<r<R、L≥0、A≥0、原圆心first margin/严格间距/全盘位于线段内，以及盘边界与盘外value≤A条件下，推出原真实能量端点差≤12·A·π·L。

该能量目标保留已有实际line lift和anchored disk family等正常前提；任意有限线段延拓的存在由另一个目标负责，不把此单包当作迭代终止或全局亚纯存在。
:::


:::theorem "s2:r10:pi-actual-finite-line" (lean := "WP.Analysis.PainleveLineContinuation.exists_actual_line_lift, WP.Analysis.PainleveLineContinuation.exists_cauchy_data_line_lift, WP.Analysis.PainleveLineContinuation.exists_pole_data_line_lift")
在同一实际PI SolutionGerm拓扑中，通过真实threshold/disk迭代、统一尺度、有限步控制及推导的能量界，对任意实际解芽g（包括极点）、任意复方向d（包括0）和任意L≥0，构造Γ:ℝ→SolutionGerm，满足Γ(0)=g、在\[0,L\]连续且(Γ(t)).point=g.point+t·d；同时在任意原Cauchy初值和原Laurent pole数据上实例化。

该子目标是实际有限线段lift的无额外延拓输入存在定理；全局单值函数及径向族联合连续性由另一个目标负责，不关闭原sector/Stokes/jump/contour/GIKM/CCH。
:::


:::theorem "s2:r10:pi-actual-global-meromorphic" (lean := "WP.Analysis.PainleveGlobal.radialLift_joint_continuous, WP.Analysis.PainleveGlobal.solution, WP.Analysis.PainleveGlobal.solution_initial_germ, WP.Analysis.PainleveGlobal.existsUnique_global_cauchy_solution, WP.Analysis.PainleveGlobal.solution_pole_germ, WP.Analysis.PainleveGlobal.solution_pole_order, WP.Analysis.PainleveGlobal.existsUnique_global_extension")
由真实有限径向lift证明实际径向family联合连续，构造同一原解芽的全局连续section及实际canonical meromorphic函数solution g，保留完整初始germ并在解析点满足f″=6f²−6z。对所有复Cauchy初值给出唯一全局canonical亚纯解；对原poleData保留真实二阶极点、Laurent参数和leading limit。任意非空连通开域上的实际canonical亚纯PI解都有唯一同函数全局延拓。

canonical MeromorphicNF用于排除任意改变极点值的伪函数；原ODE只在实际解析点断言，极点保留真实germ。未证明新sector无极点、特定Stokes常数、jump、contour或原GIKM/CCH存在。
:::


:::theorem "s2:r10:borel-actual-disk-algebra" (lean := "WP.Analysis.PainleveBorel.isClosed_diskAlgebra, WP.Analysis.PainleveBorel.DiskAlgebra, WP.Analysis.PainleveBorel.DiskAlgebra.instCompleteSpace, WP.Analysis.PainleveBorel.DiskAlgebra.isometry_val, WP.Analysis.PainleveBorel.DiskAlgebra.continuousOn_extendValue, WP.Analysis.PainleveBorel.DiskAlgebra.dist_eval_le")
对每个实半径ρ，在真实C(closedBall(0,ρ),ℂ)的sup metric中定义实际DiskAlgebra：函数在闭盘连续，其原extendValue在开盘解析。由真实局部一致收敛的解析性保持证明该集合闭，安装原sup metric的CompleteSpace/zero/inhabited实例，并证明包含映射等距、实际点值受sup norm/distance控制，覆盖零与负半径。

严格区分开盘解析与闭盘连续；未宣称闭盘邻域解析。此处只完成实际完备metric空间，尚未打包代数环结构或证明Euler/Volterra自映射、analyticpair contraction、local\_form与原CCH。
:::


:::theorem "s2:pi:actual-native-small" (lean := "WP.Analysis.PainleveBorel.actualNativePI_meromorphic, WP.Analysis.PainleveBorel.actualNativePI_ode, WP.Analysis.PainleveBorel.actualNativeSolution_eq_laplace, WP.Analysis.PainleveBorel.actualNativeSolution_nativeSmall, WP.Analysis.PainleveBorel.actualNativeSolution_original_ray")
对原两个 Side，构造同一原 PI 的全局规范亚纯解及真实原生变换，保留归一化 u″=6u²−6z、原 392/625 项和完整 NativeSmall 三字段。该实际变换在原主支域等于同一既有 Laplace 和，并在每个原允许方向的充分大正实自变量上等于原沿射线积分。

这是实际 NativeSmall 的构造；任意小解的 CCH 参数分类及完整 CCH 仍开放。
:::


:::theorem "s2:pi:gikm-actual-five-fields" (lean := "WP.Analysis.PainleveGIKMActual.family_periodic, WP.Analysis.PainleveGIKMActual.family_rotation, WP.Analysis.PainleveGIKMActual.family_sector_analytic, WP.Analysis.PainleveGIKMActual.family_ode, WP.Analysis.PainleveGIKMActual.family_fixed_algebraic")
对同一实际旋转 family，证明原五周期、旋转关系、完整宽扇区解析性、全平面解析点 PI 方程及固定阶代数渐近。保留所有整数指标和所有自然数截断阶，取原 zeroInstantonCoefficient；渐近保留闭角端点及原误差指数，常数可依赖固定指标、阶数与角余量。

五个字段是原 GIKM 的部分实现；Stokes、jump、contour 和完整 GIKM 存在仍开放。
:::


:::theorem "s2:pi:common-realization" (lean := "WP.Analysis.PainleveCommonRealization.baseSolution_eq_actualNativePI_lower, WP.Analysis.PainleveCommonRealization.actualNativeSolution_lower_eq_base_transform, WP.Analysis.PainleveCommonRealization.family_zero_eq_actualNativePI_lower, WP.Analysis.PainleveCommonRealization.base_transform_nativeSmall")
证明实际 GIKM 基解与下侧实际 PI 在全平面是同一规范亚纯函数，包括极点取值；同一 family 零号解也等于该函数。其原生变换与同一下侧实际原生解严格相等，并运输已经构造的完整 NativeSmall 实例。

该共同识别只覆盖所列准确端点，未装配完整 GIKM 或 CCH，也未完成主定理最终接入。
:::



以上辅助块保留各自交付范围；完整CCH实际存在由以下共同实现给出。

:::theorem "s2:cch:original-existence" (lean := "WP.External.PainleveAnalytic.CCHData, WP.External.PainleveAnalytic.exists_cch_data")
原 CCHData 存在目标保持原类型，现由真实 slit Borel 函数、同一局部归一化见证和原生小解参数构造完整16字段。参数极限对所有原 NativeSmall 成立；没有增加外层数学接口。

Stokes 系数仍为原允许的符号量；GIKM 的数值 jump 和 contour 仍开放。
:::

:::theorem "s2:cch:actual-data" (lean := "WP.Analysis.PainleveCCHActual.actualCCHData, WP.Analysis.PainleveCCHActual.actualCCHData_nonempty, WP.Analysis.PainleveCCHActual.actualCCHData_H0, WP.Analysis.PainleveCCHActual.actualCCHData_parameter, WP.Analysis.PainleveCCHActual.actualCCHData_local_witness, WP.Analysis.PainleveCCHActual.actualCCHData_S_ne_zero")
同一 actualCCHData 的 H₀ 字面上是 slitBorelH，参数字面上是 actualRealStableParameter，S、α、β、r 来自同一实际局部形式联合见证。全部16原字段已证明，包括原 signed anti-Stokes 极限和零参数的原固定方向 Laplace 实尾公式；S 的非零来自同一实际局部形式。

本块完成所列CCH共同实现；GIKM、实际DM/WP与主定理最终实例化继续开放。
:::



:::theorem "s2:gikm:ordered-sides" (lean := "WP.Analysis.PainleveAdjacentActual.family_one_eq_actualNativePI_upper, WP.Analysis.PainleveAdjacentActual.ordered_family_difference_laplace")
同一原family1在整个复平面（包含规范pole值）识别为actualNativePI.upper，原family0为同一lower。每个固定0<φ<π/2的实尾上，原family1−family0精确等于q²\*(Laplace\[-φ\]−Laplace\[+φ\])；保留依赖该固定角度的阈值，不声称φ→0的一致估计。
:::

:::theorem "s2:gikm:symbolic-jumps" (lean := "WP.Analysis.PainleveOrderedJumpActual.ordered_family_leading_symbolic, WP.Analysis.PainleveOrderedJumpActual.ordered_family_fixed_order_symbolic, WP.Analysis.PainleveOrderedJumpActual.actualSymbolicBCoefficient_recursion")
原有序跳跃的symbolic首阶和每个固定m的完整渐近，以同一实际piStokesMultiplier作分母；同一实际b表满足原递推，保留0..m求和和−5(m+1)/4误差。尚未把该symbolic乘子识别为数值−S₁，也不由这些结论提供完整GIKMData。
:::

:::theorem "s2:gikm:actual-coefficient-contour" (lean := "WP.Analysis.PainleveContourActual.actual_coefficient_contour")
对同一实际family、zeroInstantonCoefficient和actualContourRadius>0，证明原coefficient\_contour完整字段：∀ρ≥R，∃Cρ>0，∀g≥1；保留Ici积分可积、5/(2πi)、5g−2及Cρρ^(5g)误差。此字段不证明数值Stokes，也不提供无条件GIKMData。
:::

:::theorem "s2:gikm:borel-trace-reduction" (lean := "WP.Analysis.PainleveConnectionValue.borelNonlinearTrace_limit, WP.Analysis.PainleveConnectionValue.numeric_connection_iff_trace_evaluation")
真实borelNonlinearTrace在b→(π/2)−的复数极限为−√2\*actualCCHLocalS−49π/625。已证literal数值S等式与指定trace数值极限的精确iff；指定数值trace极限尚未证明，不能用该iff给数值目标交付。
:::

:::theorem "s2:gikm:numerical-stokes-open" (lean := "WP.Analysis.PainleveConditionalGIKM.conditional_nonempty_gikm_data, WP.Analysis.PainleveConditionalGIKM.actual_numerical_stokes_iff, WP.Analysis.PainleveKapaevSaddleActual.actual_original_numerical_stokes, WP.External.PainleveAnalytic.exists_gikm_data")
原数值 Stokes 系数已在给定归一化下求出。鞍点计算给出 $`\mathrm{piStokesMultiplier}=-S_1`。原系数的等价式将它换回局部系数 $`-\sqrt{6/5}/(2\pi)`，保留原来的负号。

代入该数值等式即可构造满足原接口的 GIKM 数据。原存在性定理已在同一组数据上完成，调用时无需再传入数值系数等式。
:::

:::theorem "s2:pi13:native-energy" (lean := "WP.Analysis.PainleveNativeEnergy.actualNativeEnergy_local_flow, WP.Analysis.PainleveNativeEnergy.nativeSmall_energy_real_scaled_limit, WP.Analysis.PainleveNativeEnergy.actualNativeEnergy_real_flux_limit")
对同一实际两侧 native 解，原能量为 s=(h′)²−h²−h³/3。真实 slit 坐标内的解析点且 h′≠0 时，构造实际局部逆及精确能量微分系统。对任意原 Side、h 和 NativeSmall，证明 t⁸s(t)→−(392/625)²；两侧 canonical 解的有限 flux 积分由此得到实尾无穷上端极限。
:::

:::theorem "s2:pi13:elliptic-fibers" (lean := "WP.Analysis.PainleveNativeElliptic.nativeWeierstrass_elliptic_iff, WP.Analysis.PainleveNativeElliptic.actualNativeEnergy_elliptic_real_tail, WP.Analysis.PainleveNativeElliptic.actualNativeEnergy_local_curve_flow")
实际 Weierstrass 纤维取 a₁=0、a₂=3、a₃=0、a₄=0、a₆=3s，原速度坐标为 Y=√3·r；纤维为 elliptic 当且仅当 s≠0、s≠−4/3。相同 canonical energy 的正实轴尾部实际避开这两个值，并给出真实非奇异点。原解析、slit 及非零速度条件下，局部逆沿实际变化的能量纤维给出同一 curve flow。
:::

:::theorem "s2:pi13:fixed-fiber-exact" (lean := "WP.Analysis.PainleveNativeElliptic.nativeFiberRoot_PF_exact")
固定 s,u,r∈ℂ，保留 s≠0、s≠−4/3、r²=u³/3+u²+s 和 r≠0，实际构造中心值为 r 的局部根。证明原 ρ(s)=5/(3s(3s+4)) 与具体多项式所得商的精确导数为 r⁻³−ρ(s)r，保留完整固定纤维条件。
:::

:::theorem "s2:pi13:auxiliary-circle-periods" (lean := "WP.Analysis.PainleveNativeCircle.nativeCircleCycle_nonconstant, WP.Analysis.PainleveNativeCircle.nativeCirclePeriod_integrable, WP.Analysis.PainleveNativeCircle.nativeCircleReciprocalPeriod_integrable")
对全部满足 Re(s)<0、‖s‖<1/6 的复参数，实际构造同一光滑 Weierstrass 纤维上的非恒定闭 Path。相同 lift 的 r·du 和 du/r 两个真实 pullback 周期在完整 0≤t≤1 上可积；没有把闭 lift 或周期存在性作为输入。
:::

本 PI13 范围说明：辅助圈 γ(t)=−2−2exp(2πit) 从−4出发，方向为逆时针；其负参考参数根对按论文上半平面边界标号对应 r1/r2，论文原 C 则围 r1/r3。尚未识别两圈或其方向、paper J/Jhat、周期 basis 或非零归一化。能量本身不是 ACQ；固定纤维局部 exact differential 不等于全局实际周期 PF 方程，不能与实际变化的能量纤维混同。原负虚轴 seed、返回 matching、数值 S/hS 与无条件 GIKM 共同实现仍开放，原 PI-CONTOUR/root 不减少。

:::theorem "s2:pi-period28:auxiliary-circle-period-pf" (lean := "WP.Analysis.PainleveNativeCircle.nativeCirclePeriod_analytic, WP.Analysis.PainleveNativeCircle.nativeCirclePeriod_picard_fuchs_explicit")
原辅助圆周 γ(t)=−2−2exp(2πit)，t∈\[0,1\]，从−4逆时针；固定原负虚参考根，包围原 r1/r2 而非论文 C 的 r1/r3。实际 r du 周期在 D=\{Re(s)<0,‖s‖<1/6\} 解析，并满足 J″+5/(12s(3s+4))J=0。
:::

:::theorem "s2:pi-period28:auxiliary-circle-zero-limit" (lean := "WP.Analysis.PainleveNativeCircle.nativeCirclePeriod_zero_value, WP.Analysis.PainleveNativeCircle.nativeCirclePeriod_zero_limit_value")
同一实际辅助圆周及原参考 sheet，由原边界 lift、两半 sheet 符号与实际 primitives 得零能边界积分 +24/5，并得到从整个原 D 趋向0的极限 +24/5。
:::

:::theorem "s2:pi-period28:actual-lower-contour-period-pf" (lean := "WP.Analysis.PainleveNativeLowerContour.nativeLowerContourCycle_nonconstant, WP.Analysis.PainleveNativeLowerContour.nativeLowerContourPeriod_eq_pullback, WP.Analysis.PainleveNativeLowerContour.nativeLowerContourPeriod_picard_fuchs_explicit")
固定 u=−4+5t 的原线段−4→1，再接 u=−3/2+(5/2)exp(−πit) 的下半圆1→−4；原 lift 构成同一 regular locus 上非恒定闭 path，J 是原两段 r du pullback 之和，并在 U=\{Im(s)>0,‖s‖<1/6\} 满足同一系数的 PF。
:::

:::theorem "s2:pi-period28:actual-lower-zero-limit" (lean := "WP.Analysis.PainleveNativeLowerContour.nativeLowerContourPeriod_zero_value, WP.Analysis.PainleveNativeLowerContour.nativeLowerContourPeriod_zero_limit_value")
对该同一实际两段 lower J，独立边界 lift、dominated convergence 及线/弧 primitives 证明 J(0)=−24/5，且整个原上半小域 U 趋0的极限等于−24/5，不使用辅助圆周 +24/5 来定义其负值。
:::

:::theorem "s2:pi-period28:actual-small-circle-zero-jet" (lean := "WP.Analysis.PainleveNativeSmallCircle.nativeSmallCirclePeriod_analytic, WP.Analysis.PainleveNativeSmallCircle.nativeSmallCirclePeriod_zero, WP.Analysis.PainleveNativeSmallCircle.nativeSmallCirclePeriod_zero_hasDerivAt")
原正向单位圆 η(t)=exp(2πit) 及 r=η√(1+η/3+s/η²) 上的实际 K=∫r du，在整个 ‖s‖<1/6（含0）解析，K(0)=0、K′(0)=πi。该路径在0的正则性不使整个零纤维椭圆。
:::

:::theorem "s2:pi-period28:actual-period-wronskian-matrix" (lean := "WP.Analysis.PainleveNativePeriodBasis.actualPeriodWronskian_value, WP.Analysis.PainleveNativePeriodBasis.actualPeriodJetMatrix_isUnit")
在原 U 上，对同一 lower J 与 small K，证明 W=J K′−J′ K 恒等于−24πi/5；原两列 (J,J′) 与 (K,K′) 的实际矩阵为 unit，保留原导数、方向和归一化。
:::

本 period28 仅处理三组准确实际路径及其原周期：辅助圆周 +24/5、独立构造的顺时针 lower J −24/5、small K 的零处0与πi jet，以及共同上半域 W=−24πi/5。三真实数学根的库存覆盖4/4/20源，不是每条 claim 都需要28源。未识别论文 C/S、paper J/Jhat、整数 cycle basis、实际 energy matching 或 Poincare returns；原延期根减少0。

:::theorem "s2:pi-contour24:expanded-lower-static-periods" (lean := "WP.Analysis.PainleveNativeExpandedLower.expandedLowerPeriod_eq, WP.Analysis.PainleveNativeExpandedLower.expandedLowerReciprocalPeriod_eq")
在原小上半参数域及真实闭实参数区间，扩弧 family 的实际 J 和 L 与原 lower 两段轮廓的同一周期相等。证明真实两形式的积分换导、join 与 base 的端点消项，保持原 sheet 与方向。
:::

:::theorem "s2:pi-contour24:literal-note9-cw-static-periods" (lean := "WP.Analysis.PainleveNativeNote9Graph.nativeNote9CWPeriod_eq, WP.Analysis.PainleveNativeNote9Graph.nativeNote9CWReciprocalPeriod_eq")
将同一扩弧实线变形到 Note9 的明确六段反序 graph，加顺时针外弧并取连续负 sheet，证明此 literal 的实际 J 和 L 与同一 lower 周期相等。没有据此指定原 paper C 或其另一基周期。
:::

:::theorem "s2:pi-contour24:reciprocal-renormalization" (lean := "WP.Analysis.PainleveReciprocalRenormalization.actual_reciprocal_renormalized_limit, WP.Analysis.PainleveReciprocalRenormalization.actual_reciprocal_real_log_renormalized_limit")
沿正 t 的 it 逼近，证明同一实际 L 减 principal complex log 的极限为 −2 log 24 加 πi；使用 real log 时虚部为 3πi/2。常数来自真实分段积分的分支与端点计算，未通过修改周期定义设定。
:::

:::theorem "s2:pi-contour24:actual-j-frobenius-normal-form" (lean := "WP.Analysis.PainleveActualFrobenius.actualPeriod_frobenius_normal_form, WP.Analysis.PainleveActualFrobenius.actualPeriod_frobenius_remainder_bounds")
对同一实际 J 构造存在真实小半径的 Frobenius 正常式：analytic part P、slit 上的 F0 和正规小周期 F1 使用固定 jet 与真实 B。保留二次项以及含 log 的正确余项；不声称 F0 在零点可微，也不声称整个六分之一圆盘上无零。
:::

:::theorem "s2:pi-contour24:full-domain-positive-entry" (lean := "WP.Analysis.PainleveNote9FullDomain.nativeNote9CWPeriod_picard_fuchs_full, WP.Analysis.PainleveNote9FullDomain.positiveNote9Period_eq, WP.Analysis.PainleveNote9FullDomain.positive_base_root_zero_limit, WP.Analysis.PainleveNote9FullDomain.positiveNote9Period_local_normal_form")
在原 D⁺ 半径 21/4 上，证明同一 Note9 literal 的解析性、实际 PF 和正 sheet 入口。完整 reverse 加 root flip 保静态 J/L，并给 base −4 的真实正 sheet 零极限及同一局部正常式；不把该双翻推广到 moving forcing。
:::

:::theorem "s2:pi-contour24:cardano-exact-root-labels" (lean := "WP.Analysis.PainleveCardano.nativeCubic_eq_zero_iff, WP.Analysis.PainleveCardano.nativeRootPolynomial_simple, WP.Analysis.PainleveCardano.nativeRoot1_unique, WP.Analysis.PainleveCardano.nativeRoot2_unique, WP.Analysis.PainleveCardano.nativeRoot3_unique")
在整个上半参数平面，以两主平方根乘积及主 log 的真实 Cardano 构造给同一 native cubic 的三个解析单根及全部根。r1 位于下半且实部小于 −2，r2 位于上半，r3 位于下半且实部大于零；原尺度、互异性与多项式单根来自实际代数恒等式。
:::

本 PIcontour24 范围说明：完整保留六批 whole4 的实际定义、闭参数范围、sheet、方向和常数。FullDomain 历史语义与有限检查通过，但外围 Meta 因三条样式错误退出 1；Frobenius 历史未显式 Kernel replay。本次实际生产检查单独记录当前新 owner 的 Kernel T/V，不改写历史。original contour geometry4 不在本24源内；未借图形、J零值或相同PF宣称原 paper C/Ĉ、Prop13 factor2、整数周期基底、moving energy return、数值 S、完整 GIKM 或 Stage2 已完成。


:::theorem "s2:cch-entrance19:two-sector-amplitudes" (lean := "WP.Analysis.PainleveActualTwoSector.actual_upper_two_sector_amplitudes, WP.Analysis.PainleveActualTwoSector.actual_upper_negative_imaginary_regular")
同一原实际 upper 解在两反 Stokes 边界具有真实幅度：上轴极限为零，下轴极限为原 true µ；下轴充分远处真实解析。保持原主平方根、side 与方向，不给 µ 或 S 代入数值。
:::

:::theorem "s2:cch-entrance19:initial-jet" (lean := "WP.Analysis.PainleveActualEntry.actual_negative_initial_linear_jet")
同一原 upper 解在负虚轴充分远处具有原 linear initial jet，函数与一阶导数误差使用同一实际 native gauge 和 true µ。没有将幅度、初始化或系数匹配另加为前提。
:::

:::theorem "s2:cch-entrance19:logarithmic-window" (lean := "WP.Analysis.PainleveLogEntrance.actual_logarithmic_window_control, WP.Analysis.PainleveLogEntrance.actual_upper_window_uniform_jet")
同一原 n 索引的真实对数横窗上证明解析、无极点和统一的函数及一阶导数控制。原 windowPoint、windowScale、profile 与 true µ 不变，控制来自真实 ODE 和 barrier。
:::

:::theorem "s2:cch-entrance19:native-sequence" (lean := "WP.Analysis.PainleveEntranceSequence.exists_actual_native_entrance_sequence")
构造同一原 upper 解的真实 h 等于 −4 入口序列；不平移原 n，明确有限 fallback，原窗、解析性、横截导数极限和逃向无穷使用同一序列见证。
:::

:::theorem "s2:cch-entrance19:leading-energy" (lean := "WP.Analysis.PainleveEntranceEnergy.actual_window_scaled_energy, WP.Analysis.PainleveEntranceEnergy.actual_window_imaginary_energy")
在同一实际能量和原窗上，对任意趋向原中心的窗参数证明复能量 leading 系数为 8(3+sqrt3 i)/5，虚部的原 scale 极限为 24/5。没有把 leading 极限宣称为完整定量余项。
:::

:::theorem "s2:cch-entrance19:full-assumption24" (lean := "WP.Analysis.PainleveEntranceEnergy.exists_actual_entrance_assumption24")
在同一实际 upper、true µ、原 n 及实际能量上完整构造 Assumption24。无外层输入的定理同时给同一 w、x、N0，保留有限 fallback、解析且 h 等于 −4、一阶导数极限、逃向无穷、两条能量极限及对每个正 m 的最终全部不等式。
:::

本 CCHentrance19 范围说明：只接入五包完整19源，所有结果使用原 actual upper、n、true µ、side/sign、同一能量与原 K。实际符号 S 已由原 Borel local witness 构造；此处使用该标量数据不证明其数值等式，也不把它列为正常数值前提。原 CCHData 的闭实现由 actualCCHData 逐声明识别，原 GIKM 数值 hS 与原存在性仍开放。本批不含 prefix、initial matching、long partial、critical returns、数值 S 或完整(168)量化余项，未关闭 GIKM、WP/MAIN 或 Stage2。


:::theorem "s2:cch-trajectory22:weak-period-matching" (lean := "WP.Analysis.PainleveInitialMatching.exists_actual_initial_period_matching")
同一原实际 upper 解、原整数 n、真实 µ 与实际能量的入口序列保留完整 AS24 字段，给对数加权能量控制及原(169)同一常数的 o(1) 匹配。这里没有证明 strong169 或 strong168 的定量余项，也没有代入数值 S。
:::

:::theorem "s2:cch-trajectory22:local-positive-prefix" (lean := "WP.Analysis.PainlevePositivePrefix.exists_actual_positive_prefix_initial_data, WP.Analysis.PainlevePositivePrefix.exists_actual_positive_local_prefix")
同一原正 sheet 入口构造实际初始化关系和 upper 解的真实局部 inverse germ。保留原局部存在范围和同一能量对象，不将这一个局部 germ 说成完整正向长环。
:::

:::theorem "s2:cch-trajectory22:three-piece-prefix" (lean := "WP.Analysis.PainlevePositivePrefix.exists_actual_positive_threepiece_prefix")
同一原解和入口的前三条完整非临界 piece 按原正向顺序拼接，实际解析性、函数、一阶 jet 与移动能量均识别到同一 upper 解，保原强迫项。
:::

:::theorem "s2:cch-trajectory22:root-static-orientation" (lean := "WP.Analysis.PainleveOriginalContour.nativeRoot1_mem_enclosed, WP.Analysis.PainleveOriginalContour.nativeRoot2_not_mem_closure, WP.Analysis.PainleveOriginalContour.negative_whole_lift_unique, WP.Analysis.PainleveOriginalContour.positiveLongPartial_reverse_all_times, WP.Analysis.PainleveOriginalContour.negativeLongPartial_local_normalization")
在原 Ω 中证明指定根在内或在外，真实 whole lift 由基点 sheet 唯一确定；静态长 partial 给全时反向换元及既定局部正规化。这些是明确实际轮廓的几何结论，未认定原 paper C 或 Ĉ 的完整方向及 cut 因子。
:::

:::theorem "s2:cch-trajectory22:long-static-margin" (lean := "WP.Analysis.PainleveLongPartial.positiveLongPartial_zero_critical, WP.Analysis.PainleveLongPartial.positiveLongPartial_critical_gap, WP.Analysis.PainleveLongPartial.exists_actual_entrance_critical_margin")
原 positiveLongPartial false 0 在第四 piece 四分之一处的真实零边界值、48/5 gap 与同一实际入口静态 margin 均有证明。静态界不代表移动能量下的 return 不变量。
:::

:::theorem "s2:cch-trajectory22:critical-segment" (lean := "WP.Analysis.PainleveCriticalSegment.exists_actual_positive_critical_segment")
在同一原 upper、入口、实际能量及前三段 prefix 上，通过 centered Banach 方程与普通连续延续构造完整第四临界 piece，越过零点后保正确 sheet，到达真实 h 等于 −1−i。其余段、完整长环、first return 和数值 S 仍开放。
:::

本 CCHtrajectory22 范围说明：只接入六包完整 22 源，使用正式 PI24 与 CCH19 的同一实际对象，私有 canonical 父库不重复复制。工具内同见证检查仅选择一次原 AS24，保全部字段，并将 matching、prefix 与第四临界段的 generic 定理实例化到同一 w、x 与能量。实际符号 S 是已构造的复数数据，不是其数值等式；各条 CCHData 闭实现角色逐声明核对，不能由安全缓存推空角色。未完成原 C/Ĉ/cut 规范、其余 piece、fullcycle、firstreturn、strong169/strong168、数值 S、GIKM 或 WP/MAIN；Stage2 仍开放。


:::theorem "s2:pi-fullcycle4:log-suffix" (lean := "WP.Analysis.PainlevePositiveSuffix.exists_log_suffix_field, WP.Analysis.PainlevePositiveSuffix.exists_log_suffix_flow, WP.Analysis.PainlevePositiveSuffix.exists_actual_log_suffix_piece")
保完整log-radius BCF球上的真实Volterra构造及根管，保原784/625 forcing；同一actual upper解在后三段全部闭端点普通解析，以真实ODE唯一性和first-pole排除识别。
:::

:::theorem "s2:pi-fullcycle4:seven-pieces" (lean := "WP.Analysis.PainlevePositiveSuffix.exists_actual_matched_seven_piece_cycles, WP.Analysis.PainlevePositiveSuffix.seven_cycle_join")
只选择一次原w/x/N零匹配tuple，保原索引、小n fallback、全AS24与log-weighted weak169；同一x和sigma供应前三段、临界段及后三段，全部ordinary h/deriv/actual energy和六条真实连接。
:::

:::theorem "s2:pi-fullcycle4:first-return" (lean := "WP.Analysis.PainlevePositiveSuffix.exists_actual_positive_first_return")
同一actual upper和actual energy、原正序七段与全部FTC；返回点ordinary regular且h等于负四，实际时间返回点不同入口；在指定lift参数顺序只有两端h等于负四，且入口x乘能量增量趋正48/5。不是复时间的全局排序、不是任意初态或多圈return map。
:::

本fullcycle4仅同一actual upper解与同一次原matching tuple，原正序完整七段、全部六连接和真实移动能量forcing；沿指定lift参数顺序首次回到负四且返回时间不同入口，实际x乘能量差趋正48/5。返回能量没有设为初值；原入口n没有换成返回计数。保完整AS24、原w/x/N零、小n fallback和log-weighted weak169。强168/169、H1、任意初态return map、多圈长程控制、数值S与原GIKM存在根仍开放。构造好的actualS仅作准确Complex数据引用，不是数值hS证明或新增前提。


:::theorem "s2:pi-compact-return4:period-jet" (lean := "WP.Analysis.PainleveCompactReturn.positiveTimeCorrection_identity, WP.Analysis.PainleveCompactReturn.positivePeriod_pf, WP.Analysis.PainleveCompactReturn.exists_compact_period_jet_gap")
原actual positiveNote9周期J/L及κ=5/(3s(3s+4))，真证J二阶方程中的1/4、C型时间系数等式与固定紧集上的(J,L)共同gap；保留J自身可为零，不以独立circle周期代替。

证明由上述实际 Lean 声明给出。
:::

:::theorem "s2:pi-compact-return4:ordinary-return" (lean := "WP.Analysis.PainleveCompactReturn.exists_actual_compact_second_order_cycles, WP.Analysis.PainleveCompactReturn.exists_actual_compact_positive_return")
任意固定紧K位于Im正且norm小于5的域，保原ordinary actual upper入口jet、large norm及下半平面条件，统一产生同一x/s缩放的完整ordinary七段及非平凡指定lift首次返回。时间误差C/norm平方、能量误差C/norm立方；保留J平方B/x领先漂移，并用真实短线段I/2修正使defect为C/norm平方。常数可依赖K；不供应AS24进入bulk、K域不变量、R1/R2、多圈或numericS。

证明由上述实际 Lean 声明给出。
:::
本批仅固定紧内部ordinary实际七段的统一误差和保留漂移修正；J允许零；不提供AS24到bulk、R1、近−4/3、多圈、strong168/169或numericS。



:::theorem "s2:pi-nearzero-r1-return4:normal-cone" (lean := "WP.Analysis.PainleveNearZeroReturn.exists_nearZero_volterra_data, WP.Analysis.PainleveNearZeroReturn.exists_actual_nearZero_cycle, WP.Analysis.PainleveNearZeroReturn.exists_actual_nearZero_return")
真实 predictor margin、完整 Banach 自映射与收缩、同 actual upper 全七段 ODE/FTC 识别、指定 lift 首次非平凡返回；原 s 和正向分段顺序不改。能量误差常数 10^15，时间误差常数 2\*10^12；没有 |xs| 的新上界。
:::

:::theorem "s2:pi-nearzero-r1-return4:same-matched-second" (lean := "WP.Analysis.PainleveNearZeroReturn.exists_actual_second_nearZero_return")
只选一次既有 matching/第一圈 producer，保 w,x,N₀,p,c,q 和原 n，实际第一圈出口满足 normal cone 且 |x₁s₁|>10；用新的统一真实返回构造第二圈。旧第一圈 ≤10 仅用于旧合法正支供应，不能限制新统一返回。
:::

本批只证明 normal cone 子域的统一七段实际返回及原 matching 同一 tuple 的真实第二周期。原 s predictor、正向顺序、原 n/N₀ 与 actual upper 保留；公开能量常数为 10^15，时间常数为 2\*10^12。新统一返回没有 |xs| 上界，旧第一圈的 ≤10 只用于其合法支供应。未证明整个原 R1 或打印 7α，未完成 AS24→bulk、R1/R2 长程传播/计数、强168/169/H1 或数值 S。已构造的 actualCCHLocalS 仅作准确 Complex 数据引用，不是数值 hS 前提或证明。



:::theorem "s2:pi-actual-bulk8:fixed-bulk-height-stop" (lean := "WP.Analysis.PainleveFiniteBulk.actual_bulk_first_height_stop, WP.Analysis.PainleveFiniteBulk.actual_finite_bulk_centered_error")
同near-zero原budget真实推出首个离散能量高度hit、所有guard/相位及centered误差；ζ固定后才取阈值。
:::

:::theorem "s2:pi-actual-bulk8:same-matched-fixed-bulk" (lean := "WP.Analysis.PainleveFiniteBulk.exists_actual_entrance_to_fixed_bulk")
同w/x/N₀/p/c/q和原n，保fallback、24/logweighted/weak169、真实bulk出口及centered defect趋零；不拼独立存在witness。
:::

:::theorem "s2:pi-actual-bulk8:compact-slow-flow" (lean := "WP.Analysis.PainleveBulkAdiabatic.exists_unit_slow_flow, WP.Analysis.PainleveBulkAdiabatic.unit_slow_conserved, WP.Analysis.PainleveBulkAdiabatic.slowTrajectory_hasDerivWithinAt")
真实closedBall Banach构造；物理\[0,a\]含端点ODE=(-2J/Z,L)，原J′=L/2给ZJ守恒，不假J全域无零。
:::

:::theorem "s2:pi-actual-bulk8:macroscopic-euler-block" (lean := "WP.Analysis.PainleveBulkAdiabatic.exists_actual_adiabatic_block_constants, WP.Analysis.PainleveBulkAdiabatic.finite_compact_euler_shadow")
a固定后ρ取阈值；floor(aρ)全部前缀guard/ordinary/seven/energy/phase及sup范数K/ρ，分量和2K/ρ。
:::

:::theorem "s2:pi-actual-bulk8:absolute-corrected-q" (lean := "WP.Analysis.PainleveBulkAdiabatic.finite_correctedQ_scaled_budget, WP.Analysis.PainleveBulkAdiabatic.actual_correctedQ_family_limit")
Qhat=XJ+正半实际线积分和，保O(1)真实漂移；绝对预算4aC/ρ并趋零。
:::

:::theorem "s2:pi-actual-bulk8:same-actual-bulk-adiabatic" (lean := "WP.Analysis.PainleveBulkAdiabatic.exists_actual_bulk_adiabatic_block")
新main只取一次原bulkproducer，所有tuple/初始相位及预算实供，m→∞和m/ρ→a；j=1+τ+k而入口n不改。
:::

本批保同一原 AS24/matching tuple、原 n/N₀/fallback/logweighted 与 weak169，以及 j=1+τ+k。固定高度入口、固定慢时间普通多圈/Euler影随和绝对corrected-Q预算均用原J/L及实际upper能量；sup影随每分量K/ρ，分量和2K/ρ，corrected-Q保正半原积分和及真实O(1)漂移。Ns/Nm、终端−4/3与R2、近零绝对Q及F/G/Gamma、Jhat/全域J与K几何、强168/169/H1和数值S仍未闭。actualCCHLocalS仅是精确已构Complex datum，不是数值S豁免。




:::theorem "s2:pi:schwarz8:actual-hat-lift" (lean := "WP.Analysis.PainleveActualHat.hatRadicand_slit, WP.Analysis.PainleveActualHat.hatRoot_joins, WP.Analysis.PainleveActualHat.hatRoot_closed, WP.Analysis.PainleveActualHat.hatRoot_right_calibration, WP.Analysis.PainleveActualHat.hatRoot_base_calibration")
在原 Ω=Im(s)>0 且 norm(s)<21/4 上，原 Corollary10(ii) 八段真实 affine contour、同 principal-sqrt charts、slit、joins 和 closed lift；右侧为正根、基点为负根，实际 Weierstrass y=√3R，而周期没有√3重标度。不把 packed Jordan 或完整 frontier 分类当结论。
:::

:::theorem "s2:pi:schwarz8:hat-pf-small-circle-w" (lean := "WP.Analysis.PainleveActualHat.actualHatPeriod_hasDerivAt, WP.Analysis.PainleveActualHat.actualHatPeriod_picard_fuchs, WP.Analysis.PainleveActualHat.actualHatPeriod_eq_smallCircle, WP.Analysis.PainleveActualHat.actualHatPeriod_normalized_germ, WP.Analysis.PainleveActualHat.originalHatWronskian_value, WP.Analysis.PainleveActualHat.originalHatJetMatrix_isUnit")
在原 Ω=Im(s)>0 且 norm(s)<21/4，真实八段周期有 Jhat′=Lhat/2 和原 PF；由真实变形、普通 jets/flux/FTC 识别同一 near0 小圆 germ 后，才得原 J Jhat′−J′Jhat=−24πi/5 及实际 first-jet matrix 可逆。不是任意第二PF解，不将 joint jet 非零误写为 J 非零。
:::

:::theorem "s2:pi:schwarz8:original-root-segment" (lean := "WP.Analysis.PainleveOriginalSchwarz.originalJ_eq_rootSegment")
在完整原 Ω，使用原 Cardano labels、连续校准 prefactor a²√a、显式 cut-root 和真实三片 ribbon、两岸迹/端点 cap/方向，证明同一个 positiveNote9Period 等于实际 rootSegmentPeriod。未把 J=V、desired avoidance/homotopy 或同PF一点值识别作为输入。
:::

:::theorem "s2:pi:schwarz8:closed-beta" (lean := "WP.Analysis.PainleveOriginalSchwarz.originalJ_continuousOn_closed, WP.Analysis.PainleveOriginalSchwarz.originalJ_norm_lower_closed, WP.Analysis.PainleveOriginalSchwarz.originalBeta_ge")
同一原 J 在整个 Dbar=Im(s)≥0 且 norm(s)≤21/4 连续，包括0、−4/3及外圆；实际根段投影给 norm(J)≥1/32，原 sInf 定义的 beta≥1/32 因而为正。没有缩小到开域、换成 Jbar 或把正下界当普通前提；退化 fibers 不宣称 regular lift。
:::

:::theorem "s2:pi:schwarz8:local-schwarz-trace" (lean := "WP.Analysis.PainleveOriginalSchwarz.originalSchwarz_hasDerivAt, WP.Analysis.PainleveOriginalSchwarz.originalSchwarz_local_inverse, WP.Analysis.PainleveOriginalSchwarz.originalSchwarz_upper_trace, WP.Analysis.PainleveOriginalSchwarz.originalSchwarz_trace_normalized_limit, WP.Analysis.PainleveOriginalSchwarz.originalSchwarz_trace_im_sign")
同一个 K=actualHatPeriod/positiveNote9Period 在 Ω 有原 K′=−24πi/(5J²) 和实际 analytic local inverse 的两侧邻域恒等式；原上岸 trace 是真实 Ω 极限，近0 trace(x)/x→−5πi/24，并有原两侧虚部符号。不是 raw totalized cut 值、全H continuation、global injective/univalent 或完整三弧像。
:::

本八源仅原实际Jhat、原J根段/闭Dbar非零与beta，以及同一比值的局部Schwarz和真实上岸迹；不含Middle4/Global4，全H/全球单叶/三弧像、beta1与定量Ns/Nm/R2/terminal、strong及numeric S仍开放。



:::theorem "s2:pi:middle-global8:static-reflection" (lean := "WP.Analysis.PainleveSchwarzMiddle.originalJ_static_reflection, WP.Analysis.PainleveSchwarzMiddle.originalHat_static_reflection, WP.Analysis.PainleveSchwarzMiddle.originalSchwarz_static_reflection")
在原 reflectionLens 即 Ω 与其反射原像的交上，同一个 J、Jhat 和 K 具有精确共轭公式；通过真实根段和三角轮廓积分相消识别。保留原符号和 periodReflection，不把双翻静态公式当非自治返回。
:::

:::theorem "s2:pi:middle-global8:minus-germ" (lean := "WP.Analysis.PainleveSchwarzMiddle.originalSchwarz_minus_normalized_upper, WP.Analysis.PainleveSchwarzMiddle.originalSchwarz_minus_upper_limit")
原 K 在负4/3端点沿整个上半平面趋近时，K趋于1，且 (K−1)/(s+4/3) 趋于正5πi/24。由实际静态反射和已识别 near0 小圆规范得到；不是单条射线或强误差估计。
:::

:::theorem "s2:pi:middle-global8:middle-semicircle" (lean := "WP.Analysis.PainleveSchwarzMiddle.middleSchwarz_boundary_FTC, WP.Analysis.PainleveSchwarzMiddle.middleSchwarz_strictAntiOn, WP.Analysis.PainleveSchwarzMiddle.middleSchwarz_image, WP.Analysis.PainleveSchwarzMiddle.middleSchwarz_bijOn")
中段真实上岸迹作用于闭区间负4/3至0，原四分积分和边界 FTC 给出严格反向参数与到闭上半圆的双射，包含两个退化端点。既非原总化 cut 值，也不宣称三个全边界弧或全球单叶。
:::

:::theorem "s2:pi:middle-global8:actual-root-cycles" (lean := "WP.Analysis.PainleveGlobalPeriods.globalCycle_equation, WP.Analysis.PainleveGlobalPeriods.globalCycleLift_joins, WP.Analysis.PainleveGlobalPeriods.globalOriginal_pair_eq_local")
在整个 Im(s)>0，上下两岸真实根段在原 Weierstrass 曲线上成闭合周期，保持原有向积分和尺度；在原 Ω 上实际 global J、Jhat 分别等于原 literal 周期。不是任意同 PF 解或另选周期模型。
:::

:::theorem "s2:pi:middle-global8:global-period-pf" (lean := "WP.Analysis.PainleveGlobalPeriods.globalOriginalJ_analytic, WP.Analysis.PainleveGlobalPeriods.globalOriginalHat_analytic, WP.Analysis.PainleveGlobalPeriods.globalOriginalJ_picard_fuchs, WP.Analysis.PainleveGlobalPeriods.globalOriginalHat_picard_fuchs, WP.Analysis.PainleveGlobalPeriods.globalOriginal_pair_unique_extension")
同一真实根段周期在整个上半平面解析并满足原 PF 归一化，局部共同识别决定其解析延拓唯一性。积分核实际参数导数和局部紧支配给出结果，不引入全局倒数周期积分。
:::

:::theorem "s2:pi:middle-global8:local-schwarz" (lean := "WP.Analysis.PainleveGlobalPeriods.globalOriginalWronskian_value, WP.Analysis.PainleveGlobalPeriods.globalOriginalJ_norm_lower, WP.Analysis.PainleveGlobalPeriods.globalOriginalHat_ne_zero, WP.Analysis.PainleveGlobalPeriods.globalOriginalSchwarz_hasDerivAt, WP.Analysis.PainleveGlobalPeriods.globalOriginalSchwarz_local_inverse")
同一全上域周期保原 W=负24πi/5，实际 J 有1/32下界且 Jhat 非零，K=Jhat/J 有原导数和实际局部解析逆。所有量词为 Im(s)>0；局部逆不等于全球单射，不宣称 beta1、完整 Proposition16 或定量端点误差。
:::

本八源仅原静态反射、负端点规范极限、中段完整上半圆和整个上域的同一实际周期与局部Schwarz；不完成全球单叶、全边界分类、beta1、原67/68、Ns/Nm/R2或numeric S。

:::theorem "s2:pi:schwarz-boundary-univalence10:boundary" (lean := "WP.Analysis.PainleveUnboundedSchwarz.positiveSchwarz_bijOn, WP.Analysis.PainleveUnboundedSchwarz.negativeSchwarz_bijOn, WP.Analysis.PainleveUnboundedSchwarz.globalOriginalSchwarz_infinity_uniform, WP.Analysis.PainleveUnboundedSchwarz.compactifiedSchwarzBoundary_continuous, WP.Analysis.PainleveUnboundedSchwarz.compactifiedSchwarzBoundary_injective, WP.Analysis.PainleveUnboundedSchwarz.compactifiedSchwarzBoundary_surjOn")
同一个原 Jhat 除以 J 在正、负两条实岸的实际边界值分别给出原两条完整边界弧；无穷极限沿整个上半平面成立，真正紧化边界映射连续、单射并满射到原曲线，保留原 kappa 与 exp 的负 πi/3 规范。
:::

:::theorem "s2:pi:schwarz-boundary-univalence10:endpoints" (lean := "WP.Analysis.PainleveEndpointRates.actual_paper68_endpoint_rates, WP.Analysis.PainleveEndpointRates.globalOriginalSchwarz_endpoint_rates")
存在同一个正 eta 小于 1/100，在整个上半平面中分别满足原零端点与负4/3端点的二分之三次误差界，系数为1、线性项系数为正5πi/24。原式67中同时逼近两个端点的字面交集可能为空，不把该交集当作非空局部区域，也不据此解除原67接口。
:::

:::theorem "s2:pi:schwarz-boundary-univalence10:jordan" (lean := "WP.Topology.JordanDisk.component_covering, WP.Topology.JordanDisk.image_diskInterior_eq_inside, WP.Topology.JordanDisk.exists_complex_interior_homeomorph, WP.Topology.JordanDisk.complex_interior_injective")
对原有连续闭盘映射，在真实内部局部同胚、原边界同胚及其相容性等正常数学条件下，证明实际补集分支覆盖、准确 Jordan 内域像、存在真正全局同胚及内部单射；不将待证全局像或逆映射作为新前提。
:::

:::theorem "s2:pi:schwarz-boundary-univalence10:global" (lean := "WP.Analysis.PainleveGlobalUnivalence.actualGlobalSchwarzHomeomorph_val, WP.Analysis.PainleveGlobalUnivalence.globalOriginalSchwarz_injOn, WP.Analysis.PainleveGlobalUnivalence.globalOriginalSchwarz_image, WP.Analysis.PainleveGlobalUnivalence.originalSchwarzMap_injOn_Omega, WP.Analysis.PainleveGlobalUnivalence.actualGlobalSchwarzHomeomorph_Omega")
由同一个实际闭盘延拓和原紧化边界，在整个上半平面构造原 Kg 即 Jhat 除以 J 的全局同胚，准确像为原曲线的有界 Jordan 内域。回到原 Omega 上与原 Schwarz 映射逐点一致并单射；不把旧总化轮廓在 Omega 之外的值等同于全球解析延拓。
:::

本批仅包含原两外岸与无穷紧化、原式68端点界、真实 Jordan 闭盘桥及同一原 Kg 全球单叶。原式67字面接口、beta1、半径5显式估计、Ns、Nm、R2、数值 Stokes S、其余完整 Proposition16 量化、整套 CCH 与 GIKM 及 MAIN 仍待完成。

:::theorem "s2:pi:quantitative-schwarz8:adjacent" (lean := "WP.Analysis.PainleveAdjacentPeriod.actualAdjacentPeriod_twice, WP.Analysis.PainleveAdjacentPeriod.actualAdjacentClosed_incoming, WP.Analysis.PainleveAdjacentPeriod.actualAdjacentPeriod_uniform_lower, WP.Analysis.PainleveAdjacentPeriod.originalBeta1_pos, WP.Analysis.PainleveAdjacentPeriod.originalBeta1_empty")
原r2到r1的实际Rdu周期满足二倍积分等于同一J减Jhat，并在原闭上域作incoming延拓和均匀下界。原实数sInf定义不变：仅0<epsilon<79/12保证beta1为正；epsilon>=79/12时cutoff为空且sInf=0。
:::

:::theorem "s2:pi:quantitative-schwarz8:radius5" (lean := "WP.Analysis.PainleveRadiusFive.actual_radius_five_schwarz, WP.Analysis.PainleveRadiusFive.actual_schwarz_strip_radius")
对整个原上半平面中norm(s)>=5的每个s，同一个Kg=Jhat/J满足ImKg(s)<-2/5，故ImKg(s)>=-2/5推出norm(s)<5；实际分支、共同核积分与余项估计均由原证明给出。印刷fa辅助界问题未据此解除。
:::

:::theorem "s2:pi:quantitative-schwarz8:inverse121" (lean := "WP.Analysis.PainleveEndpointInverse.actual_schwarz_endpoint_inverse_rates, WP.Analysis.PainleveEndpointInverse.actual_paper121_endpoint_inverse")
原实际全局同胚的逆满足式121两项系数1的3/2次逆误差，线性系数同为正24i/(5pi)。两项分别要求t在实际Jordan内域、1-t在该内域；同一个0<eta<1/100与原正向68及beta1(eta)、beta1(eta/2)相容，不扩张至整个复圆盘或边界。
:::

本批仅原邻接周期及准确beta1范围、同一Kg半径5界与原式121实际逆映射端点误差；印刷67及fa辅助问题、Ns/Nm/R2/numericS、117/118多轮预算、整套CCH/GIKM与MAIN仍待完成。



:::theorem "s2:cch:original-bulk5:1" (lean := "WP.Analysis.PainleveBulkSchwarzPhase.unit_slow_schwarz_clock, WP.Analysis.PainleveBulkSchwarzPhase.physical_slow_schwarz_clock, WP.Analysis.PainleveBulkSchwarzPhase.actual_block_schwarz_phase_bound, WP.Analysis.PainleveBulkSchwarzPhase.exists_actual_bulk_schwarz_phase_block")
同原tuple与ordinary bulk几何的实际slow Schwarz clock、原频率宏观相位界及closed producer；保同hm/fallback/correctedQ和1+tau(n)+k，不升级original-epsilon0替换rate。
:::

:::theorem "s2:cch:original-bulk5:2" (lean := "WP.Analysis.PainleveOriginalBulkQ.actual_passage_Q_relative, WP.Analysis.PainleveOriginalBulkQ.matched_actual_bulk_Q_ratio")
同原first return与同actual finite passage，小height切分给复Q/x→−24/5；不是norm替换或exact discrete-Q守恒。
:::

:::theorem "s2:cch:original-bulk5:3" (lean := "WP.Analysis.PainleveOriginalBulkQ.matched_actual_bulk_frequency_ratio, WP.Analysis.PainleveOriginalBulkQ.matched_original_bulk_phase_uniform, WP.Analysis.PainleveOriginalBulkQ.exists_original_bulk_epsilon_phase_block")
actual bulk frequency/original epsilon0→1，并在同宏观block上原epsilon0相位统一o(1)；保旧P/rho rate另列，不宣替换后O(1/rho)。
:::

Original epsilon0 uniform qualitative o(1), same actual tuple and complex Q; no replacement O(1/rho), full117/118/wholeD/Ns/Nm/R2/numericS/MAIN.



:::theorem "s2:cch:inverse-longer6:1" (lean := "WP.Analysis.PainleveGlobalSlowFlow.schwarzInverse_hasDerivAt, WP.Analysis.PainleveGlobalSlowFlow.inverseSlowState_hasDerivAt, WP.Analysis.PainleveGlobalSlowFlow.inverseSlow_conserved")
同actual Kg homeomorph inverse构造S与Z，证明同一乘积和真实slow ODE；保真实domain与非零条件。
:::

:::theorem "s2:cch:inverse-longer6:2" (lean := "WP.Analysis.PainleveGlobalSlowFlow.exists_inverse_segment_tube, WP.Analysis.PainleveGlobalSlowFlow.exists_actual_family_inverse_extension, WP.Analysis.PainleveGlobalSlowFlow.exists_original_inverse_flow_extension")
构造有限segment紧tube与uniform inverse-model延长；旧ordinary-return shadow仍仅原floor(a\*rho)范围。
:::

:::theorem "s2:cch:inverse-longer6:3" (lean := "WP.Analysis.PainleveLongerBlock.exists_actual_restart_block_constants, WP.Analysis.PainleveLongerBlock.actual_restart_inverse_shadow, WP.Analysis.PainleveLongerBlock.actual_restart_inverse_guard, WP.Analysis.PainleveLongerBlock.continuedOrbit_holomorphic_paths")
实际supplier从原endpoint构造restart；同原rho给suffix guards、inverse shadow及原七段holomorphic路径证书。
:::

:::theorem "s2:cch:inverse-longer6:4" (lean := "WP.Analysis.PainleveLongerBlock.exists_actual_longer_original_block, WP.Analysis.PainleveLongerBlock.continuedOrbit_prefix, WP.Analysis.PainleveLongerBlock.continuedOrbit_correctedQ_budget, WP.Analysis.PainleveLongerBlock.longerCount_family_ratio")
保同原matching tuple、hm/fallback与1+tau(n)+k；prefix含splice逐点不变，新增floor(d\*rho)真实returns并控制joined correctedQ。
:::

Old inverse-model a+h is separate from old actual shadow; genuine joined actual block uses the same original rho, actual splice product, new supplier and exact original prefix. No one-old-Q model or epsilon0 phase across the suffix; wholeD/full117118/NsNm/R2/numericS/MAIN remain OPEN.


ClockBootstrap18
:::theorem "S2-CCH-CLOCK18-CORRIDORS" (lean := "WP.Analysis.PainleveClockDomain.exists_original_middle_clock_corridors, WP.Analysis.PainleveRealClockPhase.exists_original_central_negative_phase, WP.Analysis.PainleveRealClockPhase.rhoPeriodState_is_inverseSlowZ")
同一原 closed producer tuple 的实慢钟走廊、中心负相位及真实 inverseSlowZ 校准；保持原 w/x/N0/n/fallback/correctedQ 与累计索引。
:::

:::theorem "S2-CCH-CLOCK18-MIDDLE-NEGATIVE" (lean := "WP.Analysis.PainleveMiddleClockPhase.globalOriginalHat_re_negative, WP.Analysis.PainleveMiddleClockPhase.actual_inverse_middle_period_margin, WP.Analysis.PainleveMiddleClockPhase.exists_original_middle_negative_phase")
同一原对象中段全局负相位与实际逆慢钟 period margin；所有原正常范围和相位条件保留在完整 Lean 类型。
:::

:::theorem "S2-CCH-CLOCK18-ANGULAR-READY" (lean := "WP.Analysis.PainleveAngularReturn.exists_inverse_model_next_ready, WP.Analysis.PainleveAngularReturn.old_compact_next_angular_compatibility, WP.Analysis.PainleveAngularReturn.exists_original_middle_angular_readiness")
原 inverse-model next-ready、旧 compact-next 角度相容及同原 middle angular readiness；不将模型相位前提声称为任意 eta 的原实际入口。
:::

:::theorem "S2-CCH-CLOCK18-FINITE-BOOTSTRAP" (lean := "WP.Analysis.PainleveClockBootstrap.finite_actual_clock_bootstrap, WP.Analysis.PainleveClockBootstrap.exists_actual_inverse_clock_rescaled_constants, WP.Analysis.PainleveClockBootstrap.actual_clock_shadow_correctedQ")
在完整类型中的正常 compact inverse-path phase/norm、ordinary input 与 supplier 前提下，有限 T bootstrap 构造实际逐步轨道、tube 和 correctedQ 估计；辅助缩放正确回译原 rho 与 floor(T\*rho)。
:::

:::theorem "S2-CCH-CLOCK18-SAME-OLD-PREFIX" (lean := "WP.Analysis.PainleveOriginalClockBridge.actual_return_chains_same_prefix, WP.Analysis.PainleveOriginalClockBridge.exists_angular_selector_preserving_old_blocks, WP.Analysis.PainleveOriginalClockBridge.actual_bootstrap_old_prefix_compatibility, WP.Analysis.PainleveOriginalClockBridge.exists_original_compatible_angular_prefix")
同一原 tuple、真实累计索引与整个已认证旧 k<=floor(a\*rho) 前缀上的 angular selector 相容；保留 old q/firstQ 与 spliceQ 的区别，不声称 reset 后单一旧全域流。
:::

ClockBootstrap18 仅交付同原 tuple 的实慢钟/负相位/角度准备、正常模型及 supplier 前提下有限 T bootstrap，以及已认证旧前缀相容。任意 eta 原入口、zeta 的先后选择、firstQ=bulkQ、reset 间单一原全域流、完整 117/118/wholeD、Ns/Nm、R2、数值 S 与 MAIN 仍未完成。scalar S 仅为真实数据依赖，不是数值 S 的前提豁免或证明。


Spectral11
:::theorem "S2-GIKM-SPECTRAL11-KAPAEV-LAX" (lean := "WP.Analysis.PainleveKapaevActual.actualKapaevY_ode, WP.Analysis.PainleveKapaevActual.actualLax_flatness, WP.Analysis.PainleveKapaevActual.actualKapaevH_hasDerivAt")
同一原 GIKM family 在实际 regular locus 的 Kapaev 变量满足原缩放 Painleve I；完整 Lax 平坦性和 Hamiltonian 导数保同坐标。
:::

:::theorem "S2-GIKM-SPECTRAL11-ENTIRE-FUNDAMENTAL" (lean := "WP.Analysis.PainleveSpectralActual.actualSpectralPsi_entire, WP.Analysis.PainleveSpectralActual.actualSpectralPsi_det_one, WP.Analysis.PainleveSpectralActual.exists_actual_spectral_fundamental")
构造原 Picard 多项式级数的同一实际整谱矩阵 Psi，保 Psi(0,x)=I、谱方程与 det=1；不宣 infinity sector 归一化或 Stokes 数据。
:::

:::theorem "S2-GIKM-SPECTRAL11-PARAMETER-COMPATIBILITY" (lean := "WP.Analysis.PainleveSpectralParameter.actualSpectralPsi_hasDerivAt_parameter, WP.Analysis.PainleveSpectralParameter.actualSpectral_zero_initial_unique, WP.Analysis.PainleveSpectralParameter.actualSpectralPsi_parameter_compatibility")
同一实际 Psi 的参数导数与零初值唯一性给正确 Psi\_x=B Psi-Psi B(0,x)；保右修正项，不把零点归一化解冒充无修正 deformation gauge。
:::

:::theorem "S2-GIKM-SPECTRAL11-INFINITY-TAIL" (lean := "WP.Analysis.PainleveInfinityActual.infinityF5_inverse_tail, WP.Analysis.PainleveInfinityActual.exists_actual_infinity_tail, WP.Analysis.PainleveInfinityActual.exists_actual_infinity_transformed_equation")
原 slit-plane branch、同实际 Psi 与真 F5 逆给 tail gauge 和 O(|lambda|^(-3/2)) remainder；W 方程保原交换子，不宣 W 趋 I、canonical sector solution 或 numerical S。
:::

Spectral11保原四scope完整正常域、138全Pi与64整Eq；202匿名example由四原完整Checks实际编译认证，不发明持久CI或额外literal Kernel。唯一Nat.rec整函数Eq保原归纳证明。actual S仅真实旧数据与当次安全闭包，数值S、GIKM原存在根、canonical infinity sectors/Stokes/RH及MAIN仍OPEN。


VerticalMatrix21

:::theorem "S2-GIKM-VERTICAL21-PHASE-MATRIX" (lean := "WP.Analysis.PainlevePhaseInverseActual.exists_actual_inverse_phase_residual, WP.Analysis.PainleveVerticalActual.exists_actual_vertical_matrix_volterra, WP.Analysis.PainleveVerticalActual.exists_actual_vertical_matrix_holomorphic_ode")
同一实际相位逆拉回 residual、完整矩阵 fixed point、holomorphy 与原带交换子的 Volterra ODE；保所有正常条件。
:::

:::theorem "S2-GIKM-VERTICAL21-ENTIRE-FRAME" (lean := "WP.Analysis.PainleveVerticalActual.exists_actual_entire_vertical_matrix_frame, WP.Analysis.PainleveVerticalActual.actualEntireMatrix_det, WP.Analysis.PainleveVerticalActual.normalizedEntireMatrix_tendsto")
同一 lambda/W 构成的 entireY 满足原 spectral ODE、det=-1、全逆与实际归一化三角。
:::

:::theorem "S2-GIKM-VERTICAL21-ETA-PRECISION" (lean := "WP.Analysis.PainleveVerticalActual.exists_actual_printed_second_precision, WP.Analysis.PainleveVerticalActual.exists_actual_printed_first_precision")
同一整个entireY保原第一和第二printed系数，仅0<eta<=1且eta范数w<=Imw子锥；不扩为全canonicalsector。
:::

:::theorem "S2-GIKM-VERTICAL21-RAY-COLUMN" (lean := "WP.Analysis.PainleveRayColumnActual.exists_actual_entire_recessive_ray_column, WP.Analysis.PainleveRayColumnActual.normalizedEntireRayColumn_tendsto, WP.Analysis.PainleveRayColumnActual.actualEntireRayColumn_matches")
原实际正ray Green fixed point及同一谱ODE的非零entire recessive列；保全正ray归一化，不声称与vertical列已识别。
:::

固定原k/x及regular-set条件，原同lambda/W/entireY与branch/深度/eta限制全保；独立positive-ray列未与vertical列识别。全canonicalsector、x-flatness、Stokes/S、GIKM root/MAIN仍OPEN。


MatrixConnections18

:::theorem "S2-GIKM-MATRIX18-1" (lean := "WP.Analysis.PainleveVerticalActual.actual_same_frame_parameter_holomorphy, WP.Analysis.PainleveVerticalActual.actualVerticalMatrix_parameter_analytic")
保持原k/x/λ及实际W/C/Y与regular-set条件，证明同一upper frame和原整谱family的参数解析性。
:::

:::theorem "S2-GIKM-MATRIX18-2" (lean := "WP.Analysis.PainleveVerticalActual.actual_same_entire_lax_frame, WP.Analysis.PainleveLowerActual.actual_same_lower_entire_lax_frame")
同一原upper与lower entire frame各满足真实spectral和parameter两条Lax方程；不把另造的解族替代原W/C/Y。
:::

:::theorem "S2-GIKM-MATRIX18-3" (lean := "WP.Analysis.PainleveCommonColumnActual.actual_common_entire_recessive_column, WP.Analysis.PainleveLowerActual.actual_lower_ray_common_column, WP.Analysis.PainleveLowerActual.actual_adjacent_upper_lower_connection, WP.Analysis.PainleveLowerActual.actualLowerConnection_locally_constant")
同一正ray/right/upper/lower列及相邻矩阵connection共同识别；connection在原trueReg每点邻域x常值，不推出跨组件或全k常值及nonlinear Pi识别。
:::

:::theorem "S2-GIKM-MATRIX18-4" (lean := "WP.Analysis.PainleveSpectralConeActual.actualPhaseInverse_closed_cone_eventually, WP.Analysis.PainleveSpectralConeActual.actual_spectral_closed_cone_second_precision, WP.Analysis.PainleveSpectralConeActual.actual_spectral_closed_cone_first_precision, WP.Analysis.PainleveOrderedJumpActual.actualOrderedPhi_numeric_limit_iff")
保原δ/η闭锥、同支逆及upper/lower一二阶printed归一化；原Φ数值极限仅与原数值S义务等价，数值条件仍OPEN。
:::

原整数k、原regular-x、λ/W/C/Y/h/H/y、所有原domain/branch/δ/η条件与完整Π保留；conditional producer仍需独立hPhi/hS数值条件，不能由scalar metadata或本批解除。


SaddleAiryModels18

:::theorem "S2-GIKM-SADDLE18-1" (lean := "WP.Analysis.PainleveKapaevSaddleActual.actualSaddleIntegral_leading, WP.Analysis.PainleveKapaevSaddleActual.actualSaddleP1_leading")
原real a>0的同一g/Gamma/真实积分与DCT首系数，保任意complex s及原action/amplitude条件。
:::

:::theorem "S2-GIKM-SADDLE18-2" (lean := "WP.Analysis.PainleveKapaevSaddleActual.actualSaddleModel_boundary_jump, WP.Analysis.PainleveKapaevSaddleActual.actualSaddleModel_full_tendsto, WP.Analysis.PainleveKapaevSaddleActual.actualSaddleModel_inverse_full_tendsto")
同原Gamma/g/C/P/M的真实full-side Plemelj jump与原显式逆的full off-contour infinity，不声称全域O(1/z)或complex参数一致性。
:::

:::theorem "S2-GIKM-SADDLE18-3" (lean := "WP.Analysis.ActualAiry.actualAiPrime_ode, WP.Analysis.ActualAiry.actualAi_rotation, WP.Analysis.ActualAiry.actualAiryPhi0_uniform_first_correction")
同一实际积分Ai/AiPrime的ODE/rotation及原N=1闭principal角窗误差，不把literal四cone原模型宣称全infinity。
:::

:::theorem "S2-GIKM-SADDLE18-4" (lean := "WP.Analysis.ActualAiry.normalizedAiryF_ray_traces, WP.Analysis.ActualAiry.normalizedAiryR_ray_traces, WP.Analysis.ActualAiry.normalizedAiryF_full_tendsto, WP.Analysis.ActualAiry.normalizedAiryR_full_tendsto")
新F保+zeta/+A并改jumps；新R保printed jump型并改-zeta/-A。二者完整full-side traces及whole off-ray N=1，不是原main Painleve RHP或同family识别。
:::

原real a>0、任意固定complex s、同Gamma/g/C/P/M、同积分Ai/AiPrime与原delta/eta/branch/角窗条件完整保留；明确新F/R辅助模型与literal Kapaev(2.32)/(2.33i)来源不相容不变。

{blueprint_graph}
