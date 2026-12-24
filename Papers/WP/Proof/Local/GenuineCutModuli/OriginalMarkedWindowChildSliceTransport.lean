import Papers.WP.Proof.Local.GenuineCutModuli.MarkedCutJointCoordinates

/-! The original marked and unmarked child readouts commute with the
actual equality of physical boundary lengths. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W₀ : ClassicalWPSource SB}
  (S : ClassicalBorderedSlices W₀) {n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local notation "P[" c "]" => pieceReference W₀ D st c
local notation "T[" c "]" => S.typeSource (D.genus c) (D.boundaryCount c) (st c)
local notation "C[" c "," x "]" => (T[c]).family.coordinates
  (D.boundaryLengths (x).val c) (cutLengthFace D x c).nonnegative

/-- An exact representative of an actual local chart coordinate is an
exact representative of the original marked piece after the length cast. -/
theorem original_marked_child_rep_of_slice_coordinate
    (U : MarkedParameters W₀ D st) (x : PositiveLengths r) (hx : U.1 = x)
    (c : Fin D.components) {Z : Set (Fin (D.boundaryCount c))}
    (b : LengthFace (D.boundaryCount c) Z)
    (hb : b.val = D.boundaryLengths x.val c)
    (ρ : BorderedWP.MarkedRepresentation (P[c]) b.val)
    (hChart : ((T[c]).family.coordinates b.val b.nonnegative).chart (BorderedWP.toMarkedClass ρ) =
      ((C[c,U.1]).chart) (U.2 c)) :
    ∃ σ : PieceRepresentation W₀ D st x.val c, σ.val = ρ.val ∧
      BorderedWP.toMarkedClass σ =
        (Eq.rec (motive := fun y _ => ∀ j : Fin D.components,
          BorderedWP.MarkedClass (P[j]) (D.boundaryLengths y.val j)) U.2 hx) c := by
  rcases U with ⟨y,V⟩
  change y = x at hx
  subst x
  rcases b with ⟨a,ha⟩
  change a = D.boundaryLengths y.val c at hb
  subst a
  exact ⟨ρ,rfl,((C[c,y]).chart).injective hChart⟩

/-- Forgetting the markings in the actual matched chamber representatives
commutes with the same literal length transport. -/
theorem original_unmarked_child_tuple_of_slice_coordinates
    (U : MarkedParameters W₀ D st) (x : PositiveLengths r) (hx : U.1 = x)
    (ρ : ∀ c : Fin D.components, PieceRepresentation W₀ D st x.val c)
    (hMarked : ∀ c, BorderedWP.toMarkedClass (ρ c) =
      (Eq.rec (motive := fun y _ => ∀ j : Fin D.components,
        BorderedWP.MarkedClass (P[j]) (D.boundaryLengths y.val j)) U.2 hx) c) :
    ∀ c, ((T[c]).toOriginal _ (cutLengthFace D x c).nonnegative) (BorderedWP.toModuli (ρ c)) =
      (Eq.rec (motive := fun y _ => PieceTuple (G := G) D y.val)
        (markedParametersToCutModuli W₀ S D st U).2 hx) c := by
  rcases U with ⟨y,V⟩
  change y = x at hx
  subst x
  intro c
  change ((T[c]).toOriginal _ (cutLengthFace D y c).nonnegative)
    (BorderedWP.forgetMarking (P[c]) _ (BorderedWP.toMarkedClass (ρ c))) =
      ((T[c]).toOriginal _ (cutLengthFace D y c).nonnegative)
        (BorderedWP.forgetMarking (P[c]) _ (V c))
  exact congrArg (fun z => ((T[c]).toOriginal _ (cutLengthFace D y c).nonnegative)
    (BorderedWP.forgetMarking (P[c]) _ z)) (hMarked c)

end WP.V5.GenuineChildCut
