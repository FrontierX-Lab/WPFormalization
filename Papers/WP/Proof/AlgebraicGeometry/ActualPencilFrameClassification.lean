import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameMotion

/-! Classification of all first-order framed pencils above the fixed curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation

open TrivSqZeroExt
open scoped DualNumber
variable {K : Type} [Field K] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K[ε])}
    {j : Y ⟶ X} (H : IsPullback j p q (Spec.map (CommRingCat.ofHom (algebraMap K K[ε]))))

variable {m h : ℕ} {C : Coordinates X} (B : AffineFrame q C (weight m h) none)

local notation "U" => C.U
local notation "V" => C.V
local notation "W" => C.U ⊓ C.V
local notation "L" => left U V
local notation "M" => right U V
local notation "I" => Fin m ⊕ Fin h

variable {i : X ⟶ Y} (hi : i ≫ j = 𝟙 X) (hp : i ≫ p = q ≫ origin K)
variable [X.IsSeparated]

include hi hp in
theorem realize_surjective [Surjective i] (E : Frames p m h) (he : Reduces i B E.2) :
    ∃ w : space B, realize H B w = E := by
  obtain ⟨⟨O, P, g, f, ho, hp', hc, hg, hf, hr⟩, x, y, ex, ey, hm, bx, by'⟩ := E
  obtain ⟨hl, hx, hy⟩ := he
  have eq (R : Y.Opens) (S : X.Opens) (e : i ⁻¹ᵁ R = S) : R = j ⁻¹ᵁ S :=
    SetLike.coe_injective (Set.preimage_injective.mpr i.surjective
      (congrArg (fun T : X.Opens => (T : Set X)) (e.trans (retract_preimage hi S).symm)))
  have eo : O = j ⁻¹ᵁ U := eq O U hl.opensU
  have ep : P = j ⁻¹ᵁ V := eq P V hl.opensV
  subst O P
  obtain ⟨a, rfl⟩ := jet_of_reduce H hi hp C.affineU C.g g hl.coordU
  obtain ⟨b, rfl⟩ := jet_of_reduce H hi hp C.affineV C.f f hl.coordV
  choose u hu using fun t : I =>
    jet_of_reduce H hi hp C.affineU (B.x (some t)) (x (some t)) (hx (some t))
  choose v hv using fun t : I =>
    jet_of_reduce H hi hp C.affineV (B.y (some t)) (y (some t)) (hy (some t))
  let z : Motion C m h := ((a, b), fun t => (u t, v t))
  have hz : Admissible B z := by
    refine ⟨(reciprocal_iff (C := C) H a b).mp hr, ?_⟩
    intro t
    apply (matches_iff H B a t (u t) (v t)).mp
    rw [← hu t, ← hv t]
    exact hm (some t)
  have h₁ : x = fun t => jet H C.affineU (B.x t) (dx z t) := by
    funext t
    cases t with
    | none => rw [ex, B.unitU, dx, jet_one]
    | some t => exact hu t
  have h₂ : y = fun t => jet H C.affineV (B.y t) (dy z t) := by
    funext t
    cases t with
    | none => rw [ey, B.unitV, dy, jet_one]
    | some t => exact hv t
  subst x y
  exact ⟨⟨z, (mem_space B z).mpr hz⟩, rfl⟩

include hi hp in
def classification [Surjective i] : space B ≃ {E : Frames p m h // Reduces i B E.2} :=
  Equiv.ofBijective (fun w => ⟨realize H B w, realize_reduces H B hi hp w⟩)
    ⟨fun _ _ he => realize_injective H B (congrArg Subtype.val he), fun E => by
      obtain ⟨w, hw⟩ := realize_surjective H B hi hp E.val E.property
      exact ⟨w, Subtype.ext hw⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
