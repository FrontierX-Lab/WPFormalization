import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalMarkedIdentity

/-! An oriented pair of based words remembered up to simultaneous conjugation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof


namespace BasedPair

def relation (G : Type) [Group G] : Setoid (G × G) where
  r p q := ∃ d, q.1 = d * p.1 * d⁻¹ ∧ q.2 = d * p.2 * d⁻¹
  iseqv := by
    constructor
    · exact fun p => ⟨1, by simp⟩
    · rintro p q ⟨d, h, k⟩
      exact ⟨d⁻¹, by rw [h]; group, by rw [k]; group⟩
    rintro p q r ⟨d, h, k⟩ ⟨b, i, j⟩
    exact ⟨b * d, by rw [i, h]; group, by rw [j, k]; group⟩

abbrev Label (G : Type) [Group G] := Quotient (relation G)

variable {G : Type} [Group G]

def label (a b : G) : Label G := Quotient.mk _ (a, b)

theorem label_eq {a b c f : G} :
    label a b = label c f ↔ ∃ d, c = d * a * d⁻¹ ∧ f = d * b * d⁻¹ :=
  Quotient.eq

def map (φ : MulAut G) : Label G → Label G :=
  Quotient.map (fun p => (φ p.1, φ p.2)) (by
    rintro p q ⟨d, h, k⟩
    exact ⟨φ d, by simp only [h, map_mul, map_inv], by simp only [k, map_mul, map_inv]⟩)

theorem map_label (φ : MulAut G) (a b : G) :
    map φ (label a b) = label (φ a) (φ b) := rfl

theorem map_mul' (φ ψ : MulAut G) (x : Label G) : map (φ * ψ) x = map φ (map ψ x) := by
  induction x using Quotient.inductionOn with
  | _ p => rfl

theorem map_id (x : Label G) : map 1 x = x := by
  induction x using Quotient.inductionOn with
  | _ p => rfl

theorem map_conj (d : G) (x : Label G) : map (MulAut.conj d) x = x := by
  induction x using Quotient.inductionOn with
  | _ p => exact (label_eq.mpr ⟨d, rfl, rfl⟩).symm

end BasedPair

end WP.Geometry.HyperbolicGaps.Normal
