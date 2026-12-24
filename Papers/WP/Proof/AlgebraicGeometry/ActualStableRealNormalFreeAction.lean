import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPairCenter

/-! A marking that fixes the gap label and the marked core is the identity. -/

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

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

variable {a b c : Deck R.val}

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

open WP.V5.Local.WPSource BasedPair
variable (M : GeometricMarkingGroup P)
local notation "π" => mappingClassOf P M

theorem conjugate_of_eq {τ : BorderedWP.MarkedRepresentation P L}
    (h : BorderedWP.toMarkedClass ρ = BorderedWP.toMarkedClass τ) :
    RepresentationConjugate ρ.val τ.val := by
  let rel := fun v w : BorderedWP.MarkedRepresentation P L => RepresentationConjugate v.val w.val
  have hr : Equivalence rel := by
    constructor
    · exact fun _ => ⟨1,by simp⟩
    · rintro v w ⟨d,hd⟩
      exact ⟨d⁻¹,fun g => by rw [hd]; group⟩
    rintro v w t ⟨d,hd⟩ ⟨e,he⟩
    exact ⟨d * e,fun g => by rw [he,hd]; group⟩
  exact hr.eqvGen_iff.mp (Quot.eqvGen_exact h)

variable (Y : BorderedWP.InversePrecompositionAction P L M)

theorem fixes_one (hA : Negative o ho A (δ a)) (hB : A ≠ move hG (δ b) A)
    (φ : M.geometricAut) (ha : φ.val a = a) (hb : φ.val b = b)
    (hf : Y.action.smul (π φ) (BorderedWP.toMarkedClass ρ) = BorderedWP.toMarkedClass ρ) :
    φ = 1 := by
  rw [Y.on_representatives] at hf
  obtain ⟨u,hu⟩ := conjugate_of_eq ρ hf.symm
  change ∀ d, ρ.val.hom (φ.val.symm d) = u⁻¹ * ρ.val.hom d * u at hu
  have hh (d : Deck R.val) (hd : φ.val d = d) :
      u * ρ.val.hom d = ρ.val.hom d * u := by
    have he := hu d
    rw [φ.val.symm_apply_eq.mpr hd.symm, mul_assoc] at he
    exact eq_inv_mul_iff_mul_eq.mp he
  have he := pair_center ρ l o ho hA hB (hh a ha) (hh b hb)
  rw [he] at hu
  apply Subtype.ext
  apply MulEquiv.ext
  intro d
  have ht := hu (φ.val d)
  rw [MulEquiv.symm_apply_apply, inv_one, one_mul, mul_one] at ht
  exact ρ.property.faithful ht.symm

theorem class_one (hA : Negative o ho A (δ a)) (hB : A ≠ move hG (δ b) A)
    (v : MappingClass P M) (hv : v • label a b = label a b)
    (hf : Y.action.smul v (BorderedWP.toMarkedClass ρ) = BorderedWP.toMarkedClass ρ) :
    v = 1 := by
  obtain ⟨φ,rfl,ha,hb⟩ := lift_pair M hv
  rw [fixes_one ρ l o ho M Y hA hB φ ha hb hf,map_one]

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
