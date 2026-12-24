import Papers.WP.Proof.AlgebraicGeometry.ActualStableNormalizedMarkedIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeGlobal

/-! Single-node smoothing without moving the other nodes, over a split small extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing

open PencilSlice.AffineLift NodeTensor

variable {A B E D K : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E] [Field K]
    {X Y Z : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K


variable [IsLocalRing A] [IsArtinianRing A]
    (σ : ℂ →+* A) (ρ : A →+* ℂ) (hρ : ρ.comp σ = RingHom.id ℂ)
    (e : A) (he : e ≠ 0) (hm : e ∈ IsLocalRing.maximalIdeal A)
    (hk : ∀ a ∈ IsLocalRing.maximalIdeal A, a * e = 0)
    (hI : IsLocalRing.maximalIdeal A = Ideal.span ({e} : Set A))
local notation "J" => Ideal.span (singleton e : Set A)
local notation "R" => A ⧸ J
local notation "j₀" => sp (Ideal.Quotient.mk (J))

local notation "L" => Spec (CommRingCat.of ℂ)
local notation "U" => Spec (CommRingCat.of R)
local notation "T" => Spec (CommRingCat.of A)

variable {g n : ℕ}
local notation "c" => IsLocalRing.closedPoint ℂ

include hρ he hm hk hI in
theorem independent_residue (F : StableMarkedCurveFamily L g n)
    (z : L ⟶ F.prestable.curve) (hz : z ≫ F.prestable.projection = 𝟙 _)
    (N : NodeNeighbourhood F.prestable.projection (z c))
    (hn : ¬ SmoothAt F.prestable.projection (z c)) :
    ∃ (G : StableMarkedCurveFamily T g n) (b : F.prestable.curve ⟶ G.prestable.curve),
      IsPullback b F.prestable.projection G.prestable.projection (sp ρ) ∧
      (∀ i, F.prestable.marks i ≫ b = sp ρ ≫ G.prestable.marks i) ∧
      (¬ ∃ t, sp ρ ≫ t = z ≫ b ∧ t ≫ G.prestable.projection = 𝟙 _) ∧
      ∀ y : L ⟶ F.prestable.curve, y ≫ F.prestable.projection = 𝟙 _ →
        ¬ SmoothAt F.prestable.projection (y c) → y c ≠ z c →
          ∃ t, sp ρ ≫ t = y ≫ b ∧ t ≫ G.prestable.projection = 𝟙 _ := by
  have hs : Function.Surjective ρ := fun x => ⟨σ x,DFunLike.congr_fun hρ x⟩
  have hh := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hs)
  obtain ⟨u,hu⟩ := residue_iso ρ hs (J) (hh.trans hI).symm
  let D := cartesianStableFamily F u.inv
  let p := F.prestable.projection
  let q := D.prestable.projection
  let r := pullback.fst p u.inv
  let w : F.prestable.curve ≅ D.prestable.curve := (asIso r).symm
  have h₀ : r ≫ p = q ≫ u.inv := pullback.condition
  have h₁ : w.hom ≫ q ≫ u.inv = p := by
    rw [← h₀]
    exact w.hom_inv_id_assoc _
  have h₂ : w.hom ≫ q = p ≫ u.hom := by
    apply (cancel_mono u.inv).mp
    rw [Category.assoc,h₁, Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have h₃ : IsPullback w.hom p q u.hom := IsPullback.of_horiz_isIso ⟨h₂⟩
  have h₄ : (z ≫ w.hom) ≫ q = u.hom := by
    rw [Category.assoc,h₂, ← Category.assoc,show z ≫ p = _ from hz,Category.id_comp]
  have h₅ : NodeNeighbourhood (q ≫ u.inv) ((z ≫ w.hom) c) :=
    N.transport w _ h₁
  let _ := D.prestable.lfp
  let _ := F.prestable.flat
  let _ := F.prestable.reduced
  let _ : IsReduced F.prestable.curve :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p
  let _ : IsReduced D.prestable.curve := by
    let _ : IsOpenImmersion w.inv := inferInstance
    exact isReduced_of_isOpenImmersion w.inv
  have hp₀ : AtWorstNodal p := by
    have he : pullback.fst p (𝟙 _) ≫ p = pullback.snd p (𝟙 _) := by
      rw [pullback.condition,Category.comp_id]
    exact atWorstNodal_transport (asIso (pullback.fst p (𝟙 _))) p he
      (F.prestable.geometricFibres ℂ (𝟙 _)).nodal
  have ht (y : L ⟶ F.prestable.curve) (hy : ¬ SmoothAt p (y c)) :
      (y ≫ w.hom) c ∉ (q ≫ u.inv).smoothLocus := by
    intro hy'
    let S := (q ≫ u.inv).smoothLocus
    let _ := smoothLocus_openRestriction_smooth (q ≫ u.inv)
    apply hy
    let x : S := ⟨_,hy'⟩
    have hS : Smooth (S.ι ≫ w.inv ≫ p) := by
      rw [← h₁,Iso.inv_hom_id_assoc]
      infer_instance
    have hv : Smooth ((S.ι ≫ w.inv) ≫ p) := by rwa [Category.assoc]
    have hx : (S.ι ≫ w.inv) x = y c := by
      change w.inv ((y ≫ w.hom) c) = _
      rw [← Scheme.Hom.comp_apply,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    rw [← hx]
    exact actualNodal_smoothOpen_smoothAt p hp₀ (S.ι ≫ w.inv) x
  obtain ⟨G,b,hb,hb',hn',hl⟩ :=
    isolated_global σ ρ hρ e he hm hk hI u hu D (z ≫ w.hom) h₄ h₅ (ht z hn)
  refine ⟨G,w.hom ≫ b,?_,?_,?_,?_⟩
  · rw [← hu]
    exact h₃.paste_horiz hb
  · intro i
    have h : F.prestable.marks i ≫ w.hom = u.hom ≫ D.prestable.marks i := by
      apply (cancel_mono w.inv).mp
      rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
      rw [Category.assoc]
      change _ = u.hom ≫ cartesianMarks p u.inv F.prestable.marks F.prestable.section_eq i ≫
        pullback.fst p u.inv
      rw [cartesianMarks_fst,Iso.hom_inv_id_assoc]
    rw [← Category.assoc,h,Category.assoc,hb',← hu, Category.assoc]
  · rw [Category.assoc] at hn'
    exact hn'
  intro y hy hy' he
  rw [← Category.assoc]
  apply hl _ _ (ht y hy')
  · rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
    exact fun hh => he (w.hom.isOpenEmbedding.injective hh)
  rw [Category.assoc,h₂,← Category.assoc,show y ≫ p = _ from hy,Category.id_comp]

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
