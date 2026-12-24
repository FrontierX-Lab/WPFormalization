import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactForcedResolventContinuation
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticRightIdentification

/-! The difference between the physical and reflected compact-source
resolvents is exactly the finite original Eisenstein combination. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators InnerProductSpace ComplexConjugate ENNReal

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open ActualOperator PartialSpectral WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- The exact original graph of the reflected remainder determines its
finite-rank difference with the nonreal physical right resolvent. -/
theorem original_compact_resolvent_reflected_graph_readout
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (s : ℂ) (hs : 1/2<s.re) (hIm : s.im≠0) (g v : V)
    (β : Fin C.count → ℂ) (F : Fin C.count → V)
    (hGraph : (v,((1-s)*(1-(1-s))) • v+g-∑ i,β i • F i) ∈ (laplacian Γ hG).graph) :
    let R := partialResolvent (laplacian Γ hG) (s*(1-s))
    R g-v = ∑ i,β i • R (F i) := by
  dsimp only
  let A := laplacian Γ hG
  let z := s*(1-s)
  let R := partialResolvent A z
  have hz : (1-s)*(1-(1-s))=z := by unfold z; ring
  have hZi : z.im=(1-2*s.re)*s.im := by
    simp only [z,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
    ring
  have hR : IsResolventAt A z := actual_laplacian_has_nonreal_resolvent Γ hG z
    (hZi ▸ mul_ne_zero (by linarith) hIm)
  obtain ⟨x,hx,hValue⟩ := A.mem_graph_iff.mp hGraph
  have hx' : (x : V)=v := hx
  have hV : A x=z • v+g-∑ i,β i • F i := by simpa only [hz] using hValue
  have hRead := partialResolvent_left A z hR x
  change R (A x-z • (x : V))=(x : V) at hRead
  have hForcing : z • v+g-(∑ i,β i • F i)-z • v=g-(∑ i,β i • F i) := by abel
  rw [hx',hV,hForcing,map_sub,map_sum] at hRead
  simp only [map_smul] at hRead
  change R g-v=∑ i,β i • R (F i)
  rw [sub_eq_iff_eq_add.mp hRead]
  abel

/-- Testing on the original compact core converts the graph identity into
the full original Eisenstein pairing, with its outgoing coefficient. -/
theorem original_compact_resolvent_reflected_pairing_readout
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1/2<s.re) (hIm : s.im≠0) (g v : V)
    (f : Q→ℂ) (hf : MemLp f 2 μ) (β : Fin C.count → ℂ) (F : Fin C.count → V)
    {T : ℝ} (hT : ∀ i, C.height i<T)
    (hF : ∀ i, (F i : Q→ℂ)=ᵐ[μ] explicitActualCuspForce Γ C i s T)
    (hSupport : ∀ i x, conj (f x)*originalIncomingCuspWave Γ C i s T x=0)
    (hGraph : (v,((1-s)*(1-(1-s))) • v+g-∑ i,β i • F i) ∈ (laplacian Γ hG).graph) :
    let R := partialResolvent (laplacian Γ hG) (s*(1-s))
    ⟪hf.toLp f,R g⟫_ℂ-⟪hf.toLp f,v⟫_ℂ =
      -∑ i,β i * (∫ x,conj (f x)*E i s x ∂μ) := by
  dsimp only
  let A := laplacian Γ hG
  let z := s*(1-s)
  let R := partialResolvent A z
  have hZi : z.im=(1-2*s.re)*s.im := by
    simp only [z,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
    ring
  have hR : IsResolventAt A z := actual_laplacian_has_nonreal_resolvent Γ hG z
    (hZi ▸ mul_ne_zero (by linarith) hIm)
  have hRead := original_compact_resolvent_reflected_graph_readout Γ C hG s hs hIm g v β F hGraph
  change R g-v = ∑ i,β i • R (F i) at hRead
  have hCoeff (i : Fin C.count) : ⟪hf.toLp f,R (F i)⟫_ℂ =
      -(∫ x,conj (f x)*E i s x ∂μ) := by
    let b := originalIncomingCuspWave Γ C i s T
    obtain ⟨hS,hP,hL⟩ := original_eisenstein_nonreal_right_smooth Γ C i hG E hE hArea s hs hIm (hT i)
    have hEclass : hL.toLp (E i s-b) = -R (F i) :=
      actual_resolvent_remainder_eq_of_smooth Γ C i hG (hT i) s hR (F i) (hF i)
        (E i s) hS hP hL
    have hInt : ⟪hf.toLp f,hL.toLp (E i s-b)⟫_ℂ = (∫ x,conj (f x)*E i s x ∂μ) := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp,hL.coeFn_toLp] with x hfx hEx
      rw [hfx,hEx,RCLike.inner_apply]
      change (E i s x-b x)*conj (f x)=_
      rw [sub_mul,mul_comm (b x) _,hSupport i x,sub_zero,mul_comm]
    simpa only [hEclass,inner_neg_right,neg_eq_iff_eq_neg] using hInt
  change ⟪hf.toLp f,R g⟫_ℂ-⟪hf.toLp f,v⟫_ℂ = _
  rw [←inner_sub_right,hRead,inner_sum]
  simp only [inner_smul_right,hCoeff,mul_neg,Finset.sum_neg_distrib]

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
