import Papers.WP.Proof.Geometry.SimpleSmallWaist.FullL1
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbital
import Papers.WP.Proof.Spectral.Huang.OrbitalPartition.Definitions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal Topology
namespace WP.V5.ActualOrbitalSplit
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Stage1.SmallWaist WP.V5.Stage1.SimpleFirstMean WP.Task2.CoefficientsWindows

/-- The literal full positive-repetition simple weight is exactly the
original finite 1..floor(T/L) sum. Neither endpoint nor nu=1 is lost. -/
theorem simple_weight_eq_finite (f:ℝ→ℝ)(T L:ℝ)(hL:0<L)
    (hf:∀x,T < |x| → f x=0):
    simpleWaistWeight f L=∑nu∈Finset.Icc 1 ⌊T/L⌋₊,
      L*f ((nu:ℝ)*L)/Real.sinh ((nu:ℝ)*L/2):=by
  let F(nu:ℕ):ℝ:=L*f ((nu:ℝ)*L)/Real.sinh ((nu:ℝ)*L/2)
  have htaux:(∑'m:ℕ,F (m+1))=∑m∈Finset.range ⌊T/L⌋₊,F (m+1):=by
    apply tsum_eq_sum
    intro m hm
    have hm':⌊T/L⌋₊ < m+1:=by
      have hn:¬m < ⌊T/L⌋₊:=fun h=>hm (Finset.mem_range.mpr h)
      omega
    have hz:=huang_repetition_vanish f T hf hL hm'
    simp only [F,hz,mul_zero,zero_div]
  have ht:simpleWaistWeight f L=∑m∈Finset.range ⌊T/L⌋₊,F (m+1):=by
    unfold simpleWaistWeight
    simpa only [F,Nat.cast_add,Nat.cast_one] using htaux
  rw [ht]
  apply Finset.sum_bij (fun m _=>m+1)
  · intro m hm
    simp only [Finset.mem_Icc]
    have h:=Finset.mem_range.mp hm
    omega
  · intro m _hm n _hn hmn
    omega
  · intro nu hnu
    refine ⟨nu-1,?_,?_⟩
    · have hh:=Finset.mem_Icc.mp hnu
      apply Finset.mem_range.mpr
      omega
    · have hh:=Finset.mem_Icc.mp hnu
      omega
  · intro m _hm
    rfl

/-- A normal actual primitive catalogue bridge, with actual simplicity,
lengths and ALL repetitions. This is an identity of the ORIGINAL orbital
function, not a new statistical assumption. -/
theorem original_orbital_eq_simple_add_nonsimple
    {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)
    (Top:MulticurveTopology.{u,v,w,z} G H)(AC:AmbientCurveCompatibility A Top)
    {g n:ℕ}(X:G.Moduli g n (fun _=>0))(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
    huangPrimitiveOrbital H X f T=fullStatistic H f X+nonsimpleOrbital (A.model g n X) f T:=by
  let E:=A.primitiveEquiv g n X
  let W(gamma:H.Primitive g n X):ℝ:=∑nu∈Finset.Icc 1 ⌊T/H.length gamma⌋₊,
    H.length gamma*f ((nu:ℝ)*H.length gamma)/Real.sinh ((nu:ℝ)*H.length gamma/2)
  have hs:fullStatistic H f X=∑gamma∈(H.shortPrimitive X T).filter H.simple,W gamma:=by
    rw [fullStatistic_eq_simpleSum H f T (fun t ht=>hf.2.2.2.2.2 t (ht.trans_le (le_abs_self t))) X]
    unfold simpleSum shortSimpleFamily
    apply Finset.sum_congr rfl
    intro gamma _hg
    exact simple_weight_eq_finite f T (H.length gamma) (H.length_pos gamma) hf.2.2.2.2.2
  have hn:nonsimpleOrbital (A.model g n X) f T=
      ∑gamma∈(H.shortPrimitive X T).filter (fun gamma=>¬H.simple gamma),W gamma:=by
    unfold nonsimpleOrbital
    apply Finset.sum_bij (fun delta _=>E.symm delta)
    · intro delta hd
      obtain ⟨hshort,hns⟩:=Finset.mem_filter.mp hd
      have hl:(A.model g n X).curves.length delta=H.length (E.symm delta):=by
        simpa only [E,Equiv.apply_symm_apply] using A.length_eq g n X (E.symm delta)
      apply Finset.mem_filter.mpr
      refine ⟨(H.mem_shortPrimitive X T (E.symm delta)).mpr ?_,?_⟩
      · rw [←hl]
        exact ((A.model g n X).curves.mem_short T delta).mp hshort
      · intro hsim
        apply hns
        have hh:=(AC.simple_iff g n X (E.symm delta)).mp hsim
        simpa only [E,Equiv.apply_symm_apply] using hh
    · intro a _ha b _hb hab
      exact E.symm.injective hab
    · intro gamma hg
      obtain ⟨hshort,hns⟩:=Finset.mem_filter.mp hg
      refine ⟨E gamma,Finset.mem_filter.mpr ⟨?_,?_⟩,E.symm_apply_apply gamma⟩
      · apply ((A.model g n X).curves.mem_short T (E gamma)).mpr
        change (A.model g n X).curves.length (E gamma)≤T
        rw [A.length_eq]
        exact (H.mem_shortPrimitive X T gamma).mp hshort
      · exact fun hs=>hns ((AC.simple_iff g n X gamma).mpr hs)
    · intro delta _hd
      have hl:(A.model g n X).curves.length delta=H.length (E.symm delta):=by
        simpa only [E,Equiv.apply_symm_apply] using A.length_eq g n X (E.symm delta)
      dsimp only [W]
      rw [hl]
  rw [hs,hn]
  unfold huangPrimitiveOrbital
  change (∑gamma∈H.shortPrimitive X T,W gamma)=_
  rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro gamma _hg
  by_cases hs:H.simple gamma <;> simp [hs]

end WP.V5.ActualOrbitalSplit
