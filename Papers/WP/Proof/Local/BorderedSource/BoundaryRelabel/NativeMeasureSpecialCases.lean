import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeRelabelling
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.QuotientMeasureRelabelling

/-! The frozen boundary relabelling holds on the zero-dimensional FN fibres,
and whenever the reindexed external boundary lengths agree pointwise. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups

universe u v w
namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.Statements

variable {Pψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Pψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}

private theorem positiveFNDomain_subsingleton_of_zero {g n : ℕ}
    (h : pantsDimension g n = 0) : Subsingleton (PositiveFNDomain g n) := by
  constructor
  intro x y
  apply Subtype.ext
  have hVector (v w : Fin (pantsDimension g n) → ℝ) : v = w :=
    funext fun i => (Fin.cast h i).elim0
  exact Prod.ext (hVector _ _) (hVector _ _)

/-- In dimension zero every true marked relabeling preserves the FN measure. -/
theorem marked_boundary_relabel_of_zero_pantsDimension (W : ClassicalWPSource B)
    (Slices : ClassicalBorderedSlices W) (g n : ℕ) (hs : WP.Stable g n)
    (hZero : pantsDimension g n = 0)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (σ : Equiv.Perm (Fin n)) :
    ∃ r : PeripheralRelabelling (W.typeData g n hs).referencePeripheral σ,
      let F := (Slices.typeSource g n hs).family
      MeasurePreserving (r.markedHomeomorph (W.typeData g n hs).referencePeripheral L)
        (BorderedWP.markedFNMeasure (F.coordinates L hL))
        (BorderedWP.markedFNMeasure (F.coordinates (L ∘ σ) (fun i => hL (σ i))))  := by
  let P := (W.typeData g n hs).referencePeripheral
  let F := (Slices.typeSource g n hs).family
  let C₀ := F.coordinates L hL
  let C₁ := F.coordinates (L ∘ σ) (fun i => hL (σ i))
  obtain ⟨r⟩ := nonempty_peripheralRelabelling P σ
  let T := r.markedHomeomorph P L
  let t := (C₀.chart.symm.trans T).trans C₁.chart
  let : Subsingleton (PositiveFNDomain g n) := positiveFNDomain_subsingleton_of_zero hZero
  have hId : t = Homeomorph.refl _ := Homeomorph.ext fun _ => Subsingleton.elim _ _
  have hPos : MeasurePreserving t (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
    rw [hId]
    exact MeasurePreserving.id _
  exact ⟨r, bordered_markedFNMeasure_preserved_of_coordinateMeasure_preserving C₀ C₁ T hPos⟩

theorem stable_boundary_relabel_of_zero_pantsDimension (W : ClassicalWPSource B)
    (Slices : ClassicalBorderedSlices W) (g n : ℕ) (hs : WP.Stable g n)
    (hZero : pantsDimension g n = 0) : StableBoundaryRelabelTarget W Slices g n hs  := by
  intro L hL σ
  obtain ⟨r, hr⟩ := marked_boundary_relabel_of_zero_pantsDimension W Slices g n hs hZero L hL σ
  exact stable_boundary_relabel_of_marked_transport W Slices g n hs L hL σ r hr

theorem stable_boundary_relabel_of_fixed_length_tuple (W : ClassicalWPSource B)
    (Slices : ClassicalBorderedSlices W) (g n : ℕ) (hs : WP.Stable g n)
    (L M : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (hM : ∀ i, 0 ≤ M i) (hEq : L = M) :
    ∃ e : G.Moduli g n L ≃ᵐ G.Moduli g n M,
      MeasurePreserving e (G.wpMeasure g n L) (G.wpMeasure g n M) ∧
      ∀ (rho : BorderedWP.MarkedRepresentation (W.typeData g n hs).referencePeripheral L)
        (tau : BorderedWP.MarkedRepresentation (W.typeData g n hs).referencePeripheral M),
        e ((Slices.typeSource g n hs).toOriginal L hL (BorderedWP.toModuli rho)) =
          (Slices.typeSource g n hs).toOriginal M hM (BorderedWP.toModuli tau) →
        ∃ C : PSL2, (BorderedWP.markedImage rho).val.group.map (MulAut.conj C).toMonoidHom =
          (BorderedWP.markedImage tau).val.group := by
  subst M
  refine ⟨MeasurableEquiv.refl _,MeasurePreserving.id _,?_⟩
  intro rho tau h
  let B := (Slices.typeSource g n hs).toOriginal L hL
  exact PeripheralRelabelling.image_group_conjugate_of_toModuli_eq
    (W.typeData g n hs).referencePeripheral L rho tau (B.injective h)

#print axioms stable_boundary_relabel_of_zero_pantsDimension
#print axioms stable_boundary_relabel_of_fixed_length_tuple

end WP.V5.BoundaryRelabelProposal
