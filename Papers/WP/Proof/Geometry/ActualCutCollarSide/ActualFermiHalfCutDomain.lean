import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualCollarSidesCutOpen

/-! Either physical radial half determines a genuine original cut component.
The axis and its closed half-band lie in that component's actual closure.
No choice of an abstract bordered model or side-containment field is used. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial
open ClassicalTargets

theorem actual_Fermi_closed_band_in_pieceDomain (Gamma : Subgroup SL(2, ℝ))
    (F : Finset (Classes.Primitive Gamma)) (e : ℍ ≃ₜ Plane) (lo hi : ℝ) (hlt : lo < hi)
    (hcut : e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ cutOpen Gamma F) :
    e.symm ((lo + hi) / 2, 0) ∈ cutOpen Gamma F ∧
    e.symm '' (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆
      pieceDomain Gamma F (e.symm ((lo + hi) / 2, 0)) := by
  let H := e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ))
  have hm : (lo + hi) / 2 ∈ Ioo lo hi := by constructor <;> linarith
  have hbase : e.symm ((lo + hi) / 2, 0) ∈ H :=
    ⟨((lo + hi) / 2, 0), ⟨hm, mem_univ _⟩, rfl⟩
  have hconn : IsPreconnected H :=
    (isPreconnected_Ioo.prod isPreconnected_univ).image _ e.symm.continuous.continuousOn
  have hcomponent : H ⊆ cutComponent Gamma F (e.symm ((lo + hi) / 2, 0)) :=
    hconn.subset_connectedComponentIn hbase hcut
  have hclosed : e.symm '' (Icc lo hi ×ˢ (univ : Set ℝ)) = closure H := by
    rw [show H = e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ)) from rfl,
      ← e.symm.image_closure, closure_prod_eq, closure_Ioo hlt.ne, closure_univ]
  refine ⟨hcut hbase, ?_⟩
  rw [hclosed]
  exact closure_mono hcomponent

def actualPrimitiveFermiChart (Gamma : Subgroup SL(2, ℝ)) [IsCancelSMul Gamma ℍ]
    (c : Classes.Primitive Gamma) : ℍ ≃ₜ Plane :=
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  axialFermiChart gamma (representedAxis_hyperbolic Gamma u gamma
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm)

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (R : ℝ) (hR : 0 < R)
    (hwidth : R ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))

include hs hd hc hR hwidth

theorem actual_positive_Fermi_half_cut_domain :
    (actualPrimitiveFermiChart Gamma c).symm (R / 2, 0) ∈ cutOpen Gamma F ∧
    (actualPrimitiveFermiChart Gamma c).symm '' (Icc 0 R ×ˢ (univ : Set ℝ)) ⊆
      pieceDomain Gamma F ((actualPrimitiveFermiChart Gamma c).symm (R / 2, 0)) := by
  have hcut : (actualPrimitiveFermiChart Gamma c).symm '' (Ioo 0 R ×ˢ (univ : Set ℝ)) ⊆
      cutOpen Gamma F := by
    rintro z ⟨p, hp, rfl⟩
    apply actual_class_collar_side_mem_cutOpen Gamma F hs hd c hc p
    · rw [abs_of_pos hp.1.1]
      exact hp.1.2.trans_le hwidth
    · exact hp.1.1.ne'
  simpa only [zero_add] using actual_Fermi_closed_band_in_pieceDomain Gamma F
    (actualPrimitiveFermiChart Gamma c) 0 R hR hcut

theorem actual_negative_Fermi_half_cut_domain :
    (actualPrimitiveFermiChart Gamma c).symm (-R / 2, 0) ∈ cutOpen Gamma F ∧
    (actualPrimitiveFermiChart Gamma c).symm '' (Icc (-R) 0 ×ˢ (univ : Set ℝ)) ⊆
      pieceDomain Gamma F ((actualPrimitiveFermiChart Gamma c).symm (-R / 2, 0)) := by
  have hcut : (actualPrimitiveFermiChart Gamma c).symm '' (Ioo (-R) 0 ×ˢ (univ : Set ℝ)) ⊆
      cutOpen Gamma F := by
    rintro z ⟨p, hp, rfl⟩
    apply actual_class_collar_side_mem_cutOpen Gamma F hs hd c hc p
    · rw [abs_of_neg hp.1.2]
      have hrad : -p.1 < R := by linarith [hp.1.1]
      exact hrad.trans_le hwidth
    · exact hp.1.2.ne
  simpa only [add_zero] using actual_Fermi_closed_band_in_pieceDomain Gamma F
    (actualPrimitiveFermiChart Gamma c) (-R) 0 (by linarith) hcut

end WP.V5.Stage1.FermiCollar
