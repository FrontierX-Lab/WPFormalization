import Papers.WP.Proof.AlgebraicGeometry.ActualPencilCoordinateMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTangentCech
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFinitePencilFlat

/-! Lifting a prescribed finite pencil on a stable family modulo a socle element.
The prescribed morphism is recovered by composition with the closed immersion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A : Type} [CommRing A] {ι : Type}
    (O : ι → Z.Opens) (u : ∀ i j, Γ(Z, O i ⊓ O j))

local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "P" => power O u
local notation "R" => actualPositivePowerPencilCoordinate O u

/-- The two coordinates defined by the given sections on the quotient family. -/
def fromSections (hu : ∀ i j, IsUnit (u i j)) {d : ℕ} (s t : L d)
    (hs : IsAffineOpen (D s)) (ht : IsAffineOpen (D t)) (hc : D s ⊔ D t = ⊤) :
    Coordinates Z where
  U := D s
  V := D t
  g := R s t
  f := R t s
  affineU := hs
  affineV := ht
  cover := hc
  basicU := actualPositivePowerPencilCoordinate_basicOpen O u hu s t
  basicV := actualPositivePowerPencilCoordinate_basicOpen O u hu t s
  reciprocal := actualPositivePowerPencilCoordinate_reciprocal O u hu s t

theorem Realizes.unique {K : Type} [Field K] {ρ : Polynomial K →+* A}
    {q : X ⟶ Spec (CommRingCat.of A)} {C : Coordinates X} {E E' : X ⟶ Line K A ρ}
    (h : Realizes K ρ q C E) (h' : Realizes K ρ q C E') : E = E' := by
  let W : Bool → X.Opens | false => C.U | true => C.V
  let T : X.OpenCover := Scheme.Cover.mkOfCovers Bool (fun b => (W b).toScheme)
    (fun b => (W b).ι) (fun x => by
      have hx : x ∈ C.U ⊔ C.V := C.cover.symm ▸ Opens.mem_top _
      exact hx.elim (fun a => ⟨false, ⟨x, a⟩, rfl⟩) (fun a => ⟨true, ⟨x, a⟩, rfl⟩))
    (fun _ => inferInstance)
  apply T.hom_ext
  intro b
  change Bool at b
  cases b
  · exact h.chartU.trans h'.chartU.symm
  · exact h.chartV.trans h'.chartV.symm

variable [IsLocalRing A] {e : A} (he : e ≠ 0) (hsq : e * e = 0)
    (hm : ∀ m ∈ IsLocalRing.maximalIdeal A, m * e = 0)

include he hsq hm in
/-- The actual reciprocal coordinates, their affine opens and their reductions
are lifted using just the vanishing of H¹ of the square on the quotient. -/
theorem exists_lift_of_sections [HasExt.{0} (AdditiveSheaves Z)]
    {q : X ⟶ Spec (CommRingCat.of A)} [Flat q] [LocallyOfFiniteType q] [IsSeparated q]
    {i : Z ⟶ X} {r : Z ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    (h : IsPullback i r q (cut e))
    (hO : iSup O = ⊤) (hu : ∀ j k, IsUnit (u j k)) {d : ℕ} (s t : L d)
    (hs : IsAffineOpen (D s)) (ht : IsAffineOpen (D t)) (hc : D s ⊔ D t = ⊤)
    (hH : Subsingleton (((SheafOfModules.toSheaf Z.ringCatSheaf).obj (P (d + d))).H 1)) :
    ∃ Q : Coordinates X, Lifts i (fromSections O u hu s t hs ht hc) Q :=
  exists_lift he hsq hm h _ (solvable_of_H1 O u hO hu s t hc hH)

include he hsq hm in
/-- A finite flat pencil on the given stable family recovering both original coordinate
maps on the prescribed small quotient. No smoothness condition is imposed on the curve. -/
theorem exists_stable_lift [HasExt.{0} (AdditiveSheaves Z)]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)
    {i : Z ⟶ F.prestable.curve} {r : Z ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    (h : IsPullback i r F.prestable.projection (cut e))
    (hO : iSup O = ⊤) (hu : ∀ j k, IsUnit (u j k)) {d : ℕ} (s t : L d)
    (hs : IsAffineOpen (D s)) (ht : IsAffineOpen (D t)) (hc : D s ⊔ D t = ⊤)
    (hH : Subsingleton (((SheafOfModules.toSheaf Z.ringCatSheaf).obj (P (d + d))).H 1))
    (ρ : Polynomial ℂ →+* A) :
    let C := fromSections O u hu s t hs ht hc
    ∃ (Q : Coordinates F.prestable.curve) (E : F.prestable.curve ⟶ Line ℂ A ρ),
      Lifts i C Q ∧ IsFinite E ∧ Flat E ∧ Realizes ℂ ρ F.prestable.projection Q E ∧
      Realizes ℂ ρ (r ≫ cut e) C (i ≫ E) := by
  let _ : IsProper F.prestable.projection := F.prestable.proper
  let _ : Flat F.prestable.projection := F.prestable.flat
  obtain ⟨Q, hQ⟩ := exists_lift_of_sections O u he hsq hm h hO hu s t hs ht hc hH
  obtain ⟨E, hE, hE'⟩ := exists_finite ℂ ρ F.prestable.projection Q
  refine ⟨Q, E, hQ, hE, actualStableFinitePencil_flat F E hE'.ground, hE', ?_⟩
  rw [← h.w]
  exact hE'.restrict hQ

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
