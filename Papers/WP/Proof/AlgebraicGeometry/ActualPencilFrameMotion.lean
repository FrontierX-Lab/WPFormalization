import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMovingFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilJetReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameLifts

/-! Faithfulness and specialization of the family of first-order frames. -/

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

abbrev Frames {A : Type} [CommRing A] {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A))
    (m h : ℕ) := Σ E : Coordinates Z, AffineFrame p E (weight m h) none

def realize (w : space B) : Frames p m h :=
  ⟨_, movingFrame H B ((mem_space B w.val).mp w.property)⟩

include hi hp in
theorem realize_reduces (w : space B) : Reduces i B (realize H B w).2 := by
  refine ⟨⟨retract_preimage hi U, retract_preimage hi V,
    jet_reduce H hi hp C.affineU C.g w.val.1.1, jet_reduce H hi hp C.affineV C.f w.val.1.2⟩,
    fun t => jet_reduce H hi hp C.affineU (B.x t) (dx w.val t),
    fun t => jet_reduce H hi hp C.affineV (B.y t) (dy w.val t)⟩

theorem realize_injective : Function.Injective (realize H B) := by
  intro v w he
  let a : Frames p m h → (Σ O : Y.Opens, Γ(Y, O) × (Primitive m h → Γ(Y, O))) :=
    fun t => ⟨t.1.U, t.1.g, t.2.x⟩
  let b : Frames p m h → (Σ O : Y.Opens, Γ(Y, O) × (Primitive m h → Γ(Y, O))) :=
    fun t => ⟨t.1.V, t.1.f, t.2.y⟩
  have ha := eq_of_heq (Sigma.mk.inj (congrArg a he)).2
  have hb := eq_of_heq (Sigma.mk.inj (congrArg b he)).2
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun t => Prod.ext ?_ ?_)
  · exact jet_inj H C.affineU C.g (congrArg Prod.fst ha)
  · exact jet_inj H C.affineV C.f (congrArg Prod.fst hb)
  · exact jet_inj H C.affineU (B.x (some t)) (congrFun (congrArg Prod.snd ha) (some t))
  · exact jet_inj H C.affineV (B.y (some t)) (congrFun (congrArg Prod.snd hb) (some t))

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
