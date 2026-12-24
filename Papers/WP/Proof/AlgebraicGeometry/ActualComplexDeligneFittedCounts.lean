import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFittedEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCommonAuxiliary

/-! Frame lengths force the correct cardinalities even in a pre-existing geometric window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace Evaluation

open Deligne.Split Deligne.Split.Vanishing ArbitraryLogarithmic

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {R : Type} [CommRing R] {g n d : ℕ} {S : Scheme.{0}}
    {G : StableMarkedCurveFamily S g n} {π : S ⟶ ground}
    {B : TripleFrame G} {C : LocalChart π d} {x : Model d}
    (A : Symbol.Germ R B C x) (y : Model d) {w : ground ⟶ S}
    (hw : A.point y ≫ A.p = w)

theorem original_of_counts {j l : ℕ} {c : ℂ} (hc : c = A.value y)
    (Q : Resolved (B.read w) j l c) (h : Fits A y Q) : OriginalEquations A y hw Q := by
  subst c w
  obtain ⟨E,he,hr⟩ := h
  obtain ⟨rfl,rfl⟩ := Split.counts E.norm.data Q.norm.data (Iso.refl _)
  exact original_of_fits A y rfl Q ⟨E,he,hr⟩

variable {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {k : DetFrames P} {i : Index Y}
    {M : Symbol.Germ R (k i) (P i).coordinates x}

theorem Realizes.equations {W : NormalWindow k i} (hW : Realizes M W)
    (y : Model d) (hy : y ∈ W.domain) :
    OriginalEquations M y (hW.projects y hy) (W.solution y hy) :=
  original_of_counts M y (hW.projects y hy) (congrFun hW.coefficient y) (W.solution y hy)
    (hW.fits y hy)

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
