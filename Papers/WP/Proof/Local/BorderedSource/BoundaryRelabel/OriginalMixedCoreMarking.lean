import Papers.WP.Proof.Local.WeilPetersson.ActualLabelledFrickeCoreBoundary
import Papers.WP.Proof.Local.WeilPetersson.FrickeCoreCalibrationTargets
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Papers.WP.Proof.Local.BorderedSource.MarkedReferenceStraightening
import Papers.WP.Proof.Local.GenuineCutModuli.Objects

/-! Read the original mixed representation itself as a genuine marked
convex core, with its actual zero labels and positive waist periods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.WeilPetersson
open WP.V5.Local.CoreMarking WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG
open WP.V5.Stage1.CyclicMetric WP.V5.SignedWPPointGap WP.V5.GenuineChildCut

section Cusps
variable {R : CofiniteSurfaceGroup} {a k : ℕ} (P : PeripheralSystem R.val (a + k))
  (L : PositiveLengths k)
  (rho : BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin a => 0) L.val))

local notation "Γ" => (BorderedWP.markedImage rho)
local notation "E" => markedReferenceDeckEquiv rho
local notation "p" i:max => P.generator (Fin.castAdd k i)

/-- The zero entries give the true ordered primitive cusp system of
the literal marked image. -/
def originalMixedCoreCusps : PeripheralSystem Γ a where
  generator i := E (p i)
  parabolic i := (rho.property.cusps (p i)).mpr
    ⟨Fin.castAdd k i,1,1,by simp,by norm_num,by simp⟩
  primitive i := by
    have hp := P.primitive (Fin.castAdd k i)
    refine ⟨fun h => hp.1 ((E).injective (h.trans (map_one E).symm)),fun d m hm hd => ?_⟩
    apply hp.2 ((E).symm d) m hm
    apply (E).injective
    rw [map_pow,MulEquiv.apply_symm_apply]
    exact hd
  distinct i j hij := by
    rintro ⟨d,hd⟩
    apply P.distinct (Fin.castAdd k i) (Fin.castAdd k j) (fun h => hij (Fin.castAdd_inj.mp h))
    refine ⟨(E).symm d,?_⟩
    rcases hd with h | h
    · left
      apply (E).injective
      rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]
      exact h
    · right
      apply (E).injective
      rw [map_mul,map_mul,map_inv,map_inv,MulEquiv.apply_symm_apply]
      exact h
  complete d := by
    let b := (E).symm d
    have hd : E b = d := MulEquiv.apply_symm_apply _ _
    have hf : rho.val.hom b = (d : PSL2) := congrArg Subtype.val hd
    rw [←hf,rho.property.cusps]
    constructor
    · rintro ⟨i,e,z,hi,hz,hb⟩
      revert hi hb
      refine Fin.addCases ?_ ?_ i
      · intro j _ hb
        refine ⟨j,E e,z,hz,?_⟩
        have hD : d = E (e*(p j)^z*e⁻¹) := hd.symm.trans (congrArg E hb)
        simpa only [map_mul,map_zpow,map_inv] using hD
      · intro j hi _
        exact ((L.property j).ne' (by simpa only [Fin.append_right] using hi)).elim
    · rintro ⟨i,e,z,hz,he⟩
      refine ⟨Fin.castAdd k i,(E).symm e,z,by simp,hz,?_⟩
      apply (E).injective
      rw [hd,map_mul,map_mul,map_zpow,map_inv,MulEquiv.apply_symm_apply]
      exact he

end Cusps

set_option maxHeartbeats 1700000 in
-- Construct the reference marking using its literal peripheral class dictionary.
/-- The actual core marking and its exact positive boundary periods
depend on the original peripheral representation and its native lift. -/
theorem original_mixed_representation_has_literal_core_marking_of_peripheral
    {R : CofiniteSurfaceGroup} {a k : ℕ} (P : PeripheralSystem R.val (a + k))
    (L : PositiveLengths k)
    (rho : BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin a => 0) L.val))
    (l : SL2Lift (Deck (BorderedWP.markedImage rho))) :
    let Γ := BorderedWP.markedImage rho
    ∃ (B : BoundarySystem Γ k)
      (M : CoreMarking R Γ P (originalMixedCoreCusps P L rho) B),
      M.representation = rho.val ∧ B.lengths = L.val := by
  intro Γ
  let V := Fin.append (fun _ : Fin a => 0) L.val
  have hfg := markedImage_fg_of_reference P V rho
    (finite_area_finitelyGenerated R.val R.property.2)
  have hnc := markedImage_noncyclic_of_reference P V rho
    (deck_not_isCyclic_of_finite_area R.val R.property.2)
  obtain ⟨B,e,hB⟩ := actual_labelled_fricke_core_boundary_of_peripheral P V rho hfg hnc l
  let j (i : Fin k) : {i : Fin (a + k) // 0 < V i} := ⟨Fin.natAdd a i,by
    simpa only [V,Fin.append_right] using L.property i⟩
  have hj : Bijective j := by
    constructor
    · intro i i' he
      apply Fin.ext
      have hh := congrArg (fun z : {i : Fin (a + k) // 0 < V i} => z.val.val) he
      change a+i.val = a+i'.val at hh
      exact Nat.add_left_cancel hh
    · rintro ⟨i,hi⟩
      revert hi
      refine Fin.addCases ?_ ?_ i
      · intro u hu
        have ht : 0 < (0 : ℝ) := by simpa only [V,Fin.append_left] using hu
        exact (lt_irrefl _ ht).elim
      · intro v hv
        exact ⟨v,rfl⟩
  let b := (Equiv.ofBijective j hj).trans e
  let C : BoundarySystem Γ k :=
    { axis := B.axis ∘ b
      frontier := fun i => B.frontier (b i)
      components := B.components.comp b.bijective
      trace_component := fun i p => B.trace_component (b i) p }
  obtain ⟨F,hF,hEqui⟩ := rho.property.marking
  let M : CoreMarking R Γ P (originalMixedCoreCusps P L rho) C :=
    { equivalence := markedReferenceDeckEquiv rho
      plane := F
      oriented := hF
      equivariant := hEqui
      cusp_labels := fun i => ⟨1,Or.inl (by simp only [one_mul,inv_one,mul_one]; rfl)⟩
      boundary_labels := fun i => by
        obtain ⟨d,hd | hd⟩ := (hB (j i)).2
        · exact ⟨d,Or.inl (Subtype.ext hd)⟩
        · exact ⟨d,Or.inr (Subtype.ext hd)⟩ }
  refine ⟨C,M,rfl,funext fun i => ?_⟩
  exact ((hB (j i)).1).trans (Fin.append_right _ _ _)

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {g a k : ℕ} {h : Stable g (a + k)} (S : ClassicalWPTypeSource SB g (a + k) h)
  (L : PositiveLengths k)
  (rho : BorderedWP.MarkedRepresentation S.referencePeripheral
    (Fin.append (fun _ : Fin a => 0) L.val))

local notation "Γ" => (BorderedWP.markedImage rho)
local notation "P" => S.referencePeripheral

/-- The same mixed representation supplies the original geometric core
marking with exactly its independently ordered positive boundary lengths. -/
theorem original_mixed_representation_has_literal_core_marking (l : SL2Lift (Deck Γ)) :
    ∃ (B : BoundarySystem Γ k)
      (M : CoreMarking S.reference Γ P (originalMixedCoreCusps P L rho) B),
      M.representation = rho.val ∧ B.lengths = L.val :=
  original_mixed_representation_has_literal_core_marking_of_peripheral P L rho l

#print axioms originalMixedCoreCusps
#print axioms original_mixed_representation_has_literal_core_marking

end WP.V5.BoundaryRelabelProposal
