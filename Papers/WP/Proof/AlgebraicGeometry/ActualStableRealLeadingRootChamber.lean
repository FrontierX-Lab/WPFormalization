import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedChildProductKernel
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ActualPantsPeripheralIsotropy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNativeRecursion

/-! The oriented cut stabilizer acts by inner automorphisms on a labelled pants chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}



open WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {w : S.Words}


open WP.V5.Local.CutTree BorderedWP.TraceCoordinates

structure RootChamber (S : Fixed) (w : S.Words) (a : Fin r → PSLAxis S.Source.val) where
  simple : IsSimpleCut S.Source.val a
  first : Fin r
  v : Vertex S.Source.val a
  R : CofiniteSurfaceGroup
  Q : PeripheralSystem R.val 3
  pants : ReferencePants R Q 0
  J : Deck R.val ≃* CutTree.componentStabilizer S.Source.val a v
  K : ℍ ≃ₜ ℍ
  isotopic : IsotopicToIdentity K
  conjugates : ∀ (d : Deck R.val) x, K ((d : PSL2) • x) = ((J d).val : PSL2) • K x
  cuffs : ∀ i, (∃ j, pslConjugateOrInverse (S.P.generator j) (J (Q.generator i)).val) ∨
    (∃ j, pslConjugateOrInverse (a j).deck (J (Q.generator i)).val)
  based : ∃ x y : Deck R.val, label (J x).val (J y).val = w

namespace RootChamber

variable {a : Fin r → PSLAxis S.Source.val} (C : RootChamber S w a)

theorem inner (f : S.M.geometricAut)
    (E : OriginalOrientedBasedCutTransport S.Source a f.val) :
    ∃ b : Deck S.Source.val, ∀ x : Deck C.R.val,
      f.val (C.J x).val = b * (C.J x).val * b⁻¹ := by
  obtain ⟨d,hd⟩ := E.exists_return_deck C.simple C.first C.v
  let N := actualGeometricMarkingGroup C.Q
  let u := originalRelativeChildAut S.P a C.simple C.Q S.M N C.v C.J C.K
    C.isotopic C.conjugates C.cuffs f E d hd
  obtain ⟨b,hb⟩ := actual_pants_peripheral_automorphism_inner C.pants u.val
    ((N.geometric_mem u.val).mp u.property).1
  refine ⟨d * (C.J b).val,fun x => ?_⟩
  have h := congrArg (fun g : MulAut (Deck C.R.val) => (C.J (g x)).val) hb
  let T := originalRelativeChamberMarking S.Source.val a f.val E.chambers E.equivariant C.v d hd
  change (C.J (C.J.symm (T (C.J x)))).val = (C.J (b * x * b⁻¹)).val at h
  rw [C.J.apply_symm_apply,map_mul,map_mul,map_inv] at h
  change d⁻¹ * f.val (C.J x).val * d = (C.J b).val * (C.J x).val * (C.J b).val⁻¹ at h
  calc
    _ = d * (d⁻¹ * f.val (C.J x).val * d) * d⁻¹ := by group
    _ = _ := by rw [h]; group

end RootChamber

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
