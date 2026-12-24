import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPAllOrderedIncidences

/-! A connected lifted chamber recovers the whole component above its image. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

universe u
variable {S : QuotientSurface.{u}} {M : Set S.Point} {U V : Set ℍ}
    {D E : Subgroup SL(2, ℝ)} {F G : ℍ ≃ₜ ℍ}

open WP.V5.Stage1.LiteralCutTransplant
open private placed_deck_ext from Papers.WP.Proof.Local.GenuineCutModuli.ActualPlacedCurveConjugacy

/-- The deck transformations on one open lift are exactly the given whole-plane action. -/
structure ChamberLift (S : QuotientSurface.{u}) (M : Set S.Point)
    (D : Subgroup SL(2, ℝ)) (F : ℍ ≃ₜ ℍ) (U : Set ℍ) : Prop where
  isOpen : IsOpen U
  connected : IsConnected U
  image : S.project '' U = M
  acts : ∀ a : D, ∃ d : S.Γ, MapsTo d.val U U ∧ ∀ x : ℍ, F (a • x) = d.val (F x)
  fibers : ∀ x ∈ U, ∀ y ∈ U, S.project x = S.project y → ∃ a : D, F (a • F.symm x) = y

def realizesChamber (S : QuotientSurface.{u}) (M : Set S.Point)
    (D : Subgroup SL(2, ℝ)) : Prop := ∃ F U, ChamberLift S M D F U

theorem ChamberLift.overlap (L : ChamberLift S M D F U) (hc : S.domain = univ)
    (d : S.Γ) {x : ℍ} (hx : x ∈ U) (hd : d.val x ∈ U) :
    MapsTo d.val U U ∧ ∃ a : D, ∀ z : ℍ, F (a • z) = d.val (F z) := by
  have hu (z : ℍ) : z ∈ S.domain := by rw [hc];trivial
  obtain ⟨a,ha⟩ := L.fibers x hx _ hd ((S.fibers _ (hu _) _ (hu _)).mpr ⟨d,rfl⟩)
  obtain ⟨b,hb,he⟩ := L.acts a
  rw [he,F.apply_symm_apply] at ha
  obtain rfl := placed_deck_ext S b d x ha
  exact ⟨hb,a,he⟩

theorem ChamberLift.contains (L : ChamberLift S M D F U) (hc : S.domain = univ)
    (hV : IsPreconnected V) (hm : S.project '' V ⊆ M) (hi : (V ∩ U).Nonempty) : V ⊆ U := by
  let O := ⋃ d : {d : S.Γ // Disjoint (d.val '' U) U}, d.val.val '' U
  have ho : IsOpen O := isOpen_iUnion fun d => d.val.val.toHomeomorph.isOpenMap _ L.isOpen
  have hd : Disjoint O U := disjoint_iUnion_left.mpr fun d => d.property
  have hu (z : ℍ) : z ∈ S.domain := by rw [hc];trivial
  have hcov : V ⊆ U ∪ O := by
    intro y hy
    have h := hm (mem_image_of_mem S.project hy)
    rw [← L.image] at h
    obtain ⟨x,hx,he⟩ := h
    obtain ⟨d,rfl⟩ := (S.fibers _ (hu _) _ (hu _)).mp he
    by_cases hdis : Disjoint (d.val '' U) U
    · exact Or.inr (mem_iUnion.mpr ⟨⟨d,hdis⟩,mem_image_of_mem _ hx⟩)
    obtain ⟨_,⟨z,hz,rfl⟩,h'⟩ := not_disjoint_iff.mp hdis
    exact Or.inl ((L.overlap hc d hz h').1 hx)
  intro y hy
  rcases hcov hy with h|h
  · exact h
  obtain ⟨_,_,hu',ho'⟩ := hV U O L.isOpen ho hcov hi ⟨y,hy,h⟩
  exact (disjoint_left.mp hd ho' hu').elim

end WP.V5.GenuineChildCut
