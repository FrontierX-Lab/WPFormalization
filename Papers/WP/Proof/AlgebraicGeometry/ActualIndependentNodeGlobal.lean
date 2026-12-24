import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeRetain
import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodePair

/-! A stable deformation that retains every other node as a liftable rational point. -/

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
    (u : Spec (CommRingCat.of ℂ) ≅ Spec (CommRingCat.of (A ⧸ Ideal.span {e})))
    (hu : u.hom ≫ sp (Ideal.Quotient.mk (Ideal.span {e})) = sp ρ)
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of (A ⧸ Ideal.span {e}))) g n)
    (z : Spec (CommRingCat.of ℂ) ⟶ F.prestable.curve)
    (hz : z ≫ F.prestable.projection = u.hom)
    (N : NodeNeighbourhood (F.prestable.projection ≫ u.inv) (z (IsLocalRing.closedPoint ℂ)))
local notation "q" => F.prestable.projection
local notation "c" => IsLocalRing.closedPoint ℂ


variable [IsReduced F.prestable.curve] [LocallyOfFinitePresentation F.prestable.projection]

include hρ he hm hk hI hu hz N in
theorem isolated_global (hn : z c ∉ ((q) ≫ u.inv).smoothLocus) :
    ∃ (G : StableMarkedCurveFamily T g n) (b : F.prestable.curve ⟶ G.prestable.curve),
      IsPullback b (q) G.prestable.projection (j₀) ∧
      (∀ i, F.prestable.marks i ≫ b = j₀ ≫ G.prestable.marks i) ∧
      (¬ ∃ t, sp ρ ≫ t = z ≫ b ∧ t ≫ G.prestable.projection = 𝟙 _) ∧
      ∀ y : L ⟶ F.prestable.curve, y ≫ q = u.hom → y c ∉ ((q) ≫ u.inv).smoothLocus →
        y c ≠ z c → ∃ t, sp ρ ≫ t = y ≫ b ∧ t ≫ G.prestable.projection = 𝟙 _ := by
  let p := (q) ≫ u.inv
  let r := pullback.fst (q) u.hom
  have h₀ : inv r ≫ pullback.snd (q) u.hom = p := by
    apply (cancel_mono u.hom).mp
    rw [Category.assoc,← pullback.condition]
    change inv r ≫ r ≫ _ = _
    rw [IsIso.inv_hom_id_assoc]
    unfold p
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  let H := prestableFieldFibre_of_iso (F.prestable.geometricFibres ℂ u.hom) (asIso r).symm h₀
  obtain ⟨M,W,hM,hW,hcov,hmz,hn',hs⟩ := PencilSlice.Independent.separation p H (z c) hn
  have hs' : Smooth ((M ⊓ W : F.prestable.curve.Opens).ι ≫ q) := by
    have hh : Smooth (((M ⊓ W : F.prestable.curve.Opens).ι ≫ p) ≫ u.hom) :=
      inferInstance
    unfold p at hh
    rwa [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id] at hh
  obtain ⟨P,r',b,_,_,hp,hn₀,hb⟩ :=
    isolated_pair σ ρ hρ e he hm hk hI u hu F z hz N hM hW hcov hs' hmz
  have hI' : (J) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, pow_two,hk e hm]
  refine PencilSlice.Independent.retain hI' σ ρ hρ F hp
    (fun _ v a => (¬ ∃ t, sp ρ ≫ t = z ≫ a ∧ t ≫ v = 𝟙 _) ∧
      ∀ y : L ⟶ F.prestable.curve, y ≫ q = u.hom → y c ∉ ((q) ≫ u.inv).smoothLocus →
        y c ≠ z c → ∃ t, sp ρ ≫ t = y ≫ a ∧ t ≫ v = 𝟙 _) ⟨hn₀,?_⟩
  exact fun y hy hny hne => hb y hy fun hm' => hne (hn' _ hm' hny)

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
