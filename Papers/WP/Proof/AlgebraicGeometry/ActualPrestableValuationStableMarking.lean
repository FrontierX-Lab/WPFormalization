import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableValuationAuxiliarySections
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableAuxiliaryTriples

/-! A prestable model over a valuation ring becomes stable after adding auxiliary sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary

open IsLocalRing
local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
variable (K : Type) [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
local notation "k" => ResidueField V
local notation "b" => Spec.algebraMap V (ResidueField V)

open TopologicalSpace
variable [Algebra ℂ V] {g n : ℕ} (F : PointedPrestableFamily (pt V) g n)

local notation "Y" => pullback F.projection (b)
local notation "j" => pullback.fst F.projection (b)

def marked {m : ℕ} (s : Fin m → (pt V ⟶ F.curve))
    (hs : ∀ i, s i ≫ F.projection = 𝟙 _)
    (hi : Function.Injective (fun i => s i (closedPoint V)))
    (hu : let _ := F.lfp
          ∀ i, s i (closedPoint V) ∈ F.projection.smoothLocus) :
    PointedPrestableFamily (pt V) g m where
  curve := F.curve
  projection := F.projection
  proper := F.proper
  lfp := F.lfp
  flat := F.flat
  connected := F.connected
  reduced := F.reduced
  geometricFibres := F.geometricFibres
  marks := s
  section_eq := hs
  disjoint := by
    let _ := F.proper
    exact fun i t h => StableReal.disjoint_over_local F.projection _ _ (hs i) (hs t) (hi.ne h)
  smoothMarks := by
    let _ := F.lfp
    exact fun i => StableReal.smooth_over_local F.projection (s i) (hu i)

include K in
/-- The projection and the total scheme are preserved. The original marks need
not be retained. On the closed fibre each component receives a triple of labels. -/
theorem stabilize :
    ∃ (m : ℕ) (D : StableMarkedCurveFamily (pt V) g m)
      (e : F.curve ≅ D.prestable.curve),
      3 ≤ m ∧ e.hom ≫ D.prestable.projection = F.projection ∧
      ∀ C ∈ irreducibleComponents ↥(pullback D.prestable.projection (b)),
        ∃ a : Fin 3 ↪ Fin m, ∀ i, fibreMarks D.prestable (b) (a i) (closedPoint k) ∈ C := by
  let _ : IsAlgClosed (k) := IntegralCover.closed_image K (residue V) residue_surjective
  let _ : IsClosedImmersion (b) := IsClosedImmersion.spec_of_surjective _ residue_surjective
  obtain ⟨m,z,s,hs,he,hu,hi,hc⟩ := choose K F
  have hm : 3 ≤ m := by
    obtain ⟨d, ⟨e⟩⟩ := exists_actualPointedPrestableGeometricFibre_componentEnumeration F (b)
    obtain ⟨a,_⟩ := hc _ (e 0).property
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a a.injective
  cases m with
  | zero => omega
  | succ m =>
    let G := marked F s hs hi hu
    have hh (i) : fibreMarks G (b) i (closedPoint k) = z i (closedPoint k) := by
      apply (j).isClosedEmbedding.injective
      change (fibreMarks G (b) i ≫ j) (closedPoint k) = j (z i (closedPoint k))
      rw [show fibreMarks G (b) i ≫ j = b ≫ s i from
        cartesianMarks_fst G.projection (b) G.marks G.section_eq i,Scheme.Hom.comp_apply,
        show b (closedPoint k) = closedPoint V from comap_closedPoint (residue V),he]
    have hG (C : Set ↥(Y)) (hC : C ∈ irreducibleComponents _) :
        ∃ a : Fin 3 ↪ Fin (m + 1), ∀ i, fibreMarks G (b) (a i) (closedPoint k) ∈ C := by
      obtain ⟨a,ha⟩ := hc C hC
      exact ⟨a, fun i => (hh _).symm ▸ ha i⟩
    have h : HasFiniteGeometricAutomorphisms G := by
      apply stable_local_pointed G (by omega)
      apply (stable_iff G (b)).mp
        (marked_geometric (cartesianPrestableFamily G (b))
          (b ≫ Spec.algebraMap ℂ V ≫ Spec.algebraMap ℚ ℂ) hG)
      exact ⟨closedPoint k,comap_closedPoint (residue V)⟩
    exact ⟨_,⟨G,h⟩,Iso.refl _,hm,Category.id_comp _,hG⟩

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary
