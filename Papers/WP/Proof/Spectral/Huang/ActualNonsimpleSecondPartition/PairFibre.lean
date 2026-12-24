import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Source

/-! The weighted ordered-pair statistic of the actual union carrier. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

universe u v

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

open Classical in
/-- The literal weighted fibre of an original union-carrier assignment.
The two primitive slots remain ordered and the coincidence terms remain. -/
def unionPairFibre (B : BorderedGeometry.{u, v})
    (J : IntersectingPair B → Set B.surface.Point) (Y : Set B.surface.Point)
    (f q : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ p ∈ (pairCatalogue B T).filter (fun p => J p = Y),
    primitiveWeight B f T p.val.1.val * primitiveWeight B q T p.val.2.val

open Classical in
/-- Minimality identifies the very same open intrinsic carrier image for
any two constructions of the supporting piece of this physical pair. -/
theorem supporting_pair_carrier_image_eq (B : BorderedGeometry.{u, v})
    (p : IntersectingPair B) (U V : SupportingPieceData B {p.val.1.val, p.val.2.val}) :
    U.piece.point '' intrinsicInterior U.piece.model =
      V.piece.point '' intrinsicInterior V.piece.model :=
  Subset.antisymm (U.minimal V.piece V.region V.boundary V.contains)
    (V.minimal U.piece U.region U.boundary U.contains)

open Classical in
/-- The statistic uses the same physical carrier even if the supporting
piece construction is changed. -/
theorem unionPairFibre_eq_of_supporting_choices (B : BorderedGeometry.{u, v})
    (P Q : ∀ p : IntersectingPair B, SupportingPieceData B {p.val.1.val, p.val.2.val})
    (Y : Set B.surface.Point) (f q : ℝ → ℝ) (T : ℝ) :
    unionPairFibre B (fun p => (P p).piece.point '' intrinsicInterior (P p).piece.model) Y f q T =
      unionPairFibre B (fun p => (Q p).piece.point '' intrinsicInterior (Q p).piece.model)
        Y f q T := by
  have h : (fun p => (P p).piece.point '' intrinsicInterior (P p).piece.model) =
      (fun p => (Q p).piece.point '' intrinsicInterior (Q p).piece.model) :=
    funext (fun p => supporting_pair_carrier_image_eq B p (P p) (Q p))
  rw [h]

open Classical in
/-- Exact grouping by the finite pool of actual union images. -/
theorem intersectingPairSum_eq_sum_unionPairFibre (B : BorderedGeometry.{u, v})
    (J : IntersectingPair B → Set B.surface.Point) (f q : ℝ → ℝ) (T : ℝ) :
    intersectingPairSum B f q T =
      ∑ Y ∈ (pairCatalogue B T).image J, unionPairFibre B J Y f q T := by
  rw [intersectingPairSum_eq_pairCatalogue]
  exact (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem J hp)
    (fun p => primitiveWeight B f T p.val.1.val * primitiveWeight B q T p.val.2.val)).symm

set_option maxHeartbeats 900000 in
-- The bound unfolds the dependent finite catalogue on each chosen carrier.
open Classical in
/-- Fixed-support uniform bound for the individual signed weighted fibre
on the same genuine carrier supplied by the original union construction. -/
theorem exists_bounded_actual_unionPairFibre (T : ℝ) (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 < D ∧ ∀ (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
      (_l : SL2Lift (sourceDeck B.surface)),
      ∃ (SP : SupportingPieceClassics B hc) (J : IntersectingPair B → CarrierImage B hc SP),
        (∀ p : IntersectingPair B, ∃ P : SupportingPieceData B {p.val.1.val, p.val.2.val},
          P.piece.point '' intrinsicInterior P.piece.model = (J p).val) ∧
        ∀ (Y : CarrierImage B hc SP) (f q : ℝ → ℝ) (b₀ b₁ : ℝ),
          0 ≤ b₀ → 0 ≤ b₁ → (∀ x, |f x| ≤ b₀) → (∀ x, |q x| ≤ b₁) →
          |unionPairFibre B (fun p => (J p).val) Y.val f q T| ≤ D*b₀*b₁ := by
  obtain ⟨C,hC,hCount⟩ := uniform_contained_catalogue_count.{u,v} (4*T) T (by positivity)
  let K := (2*(⌊2*T⌋₊ : ℝ))^2
  let D := C^2*K+1
  refine ⟨D,by dsimp only [D]; positivity,?_⟩
  intro B hc l
  obtain ⟨SP,J,hJ⟩ := exists_intersecting_pair_carriers B hc l
  refine ⟨SP,J,fun p => let ⟨P,hP,_,_⟩ := hJ p; ⟨P,hP⟩,?_⟩
  intro Y f q b₀ b₁ hb₀ hb₁ hf hq
  let F := (pairCatalogue B T).filter (fun p => J p = Y)
  have hFibre : unionPairFibre B (fun p => (J p).val) Y.val f q T =
      ∑ p ∈ F, primitiveWeight B f T p.val.1.val * primitiveWeight B q T p.val.2.val := by
    unfold unionPairFibre
    congr 1
    ext p
    simp only [F,Finset.mem_filter,Subtype.coe_inj]
  rw [hFibre]
  have hBound (p : IntersectingPair B) :
      |primitiveWeight B f T p.val.1.val * primitiveWeight B q T p.val.2.val| ≤ K*b₀*b₁ := by
    rw [abs_mul]
    have h₀ := nonsimple_primitive_weight_bound B hc l _ p.val.1.property f T b₀ hT hb₀ hf
    have h₁ := nonsimple_primitive_weight_bound B hc l _ p.val.2.property q T b₁ hT hb₁ hq
    calc
      _ ≤ ((2*(⌊2*T⌋₊ : ℝ))*b₀)*((2*(⌊2*T⌋₊ : ℝ))*b₁) :=
        mul_le_mul h₀ h₁ (abs_nonneg _) (by positivity)
      _ = K*b₀*b₁ := by dsimp only [K]; ring
  have hCard : (F.card : ℝ) ≤ C^2 := pair_fibre_card_bound B hc SP J hJ T hT C hC hCount Y
  calc
    _ ≤ ∑ p ∈ F, |primitiveWeight B f T p.val.1.val * primitiveWeight B q T p.val.2.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ F, K*b₀*b₁ := Finset.sum_le_sum (fun p _ => hBound p)
    _ = (F.card : ℝ)*(K*b₀*b₁) := by simp
    _ ≤ C^2*(K*b₀*b₁) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = (C^2*K)*b₀*b₁ := by ring
    _ ≤ D*b₀*b₁ := by unfold D; gcongr; linarith

end WP.V5.NSSecond
