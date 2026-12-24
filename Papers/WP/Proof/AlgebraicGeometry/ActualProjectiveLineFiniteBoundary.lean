import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveClosedPointAvoidance
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFiniteMapFlat
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveCurveDimensionAndPresentation
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSpecialPoints
import Mathlib.Data.ENat.SuccOrder

/-! Enlarge a proper exceptional set of the line to a labelled rational boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover

open TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K]

local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K
local notation "k" => Spec (CommRingCat.of K)

open Order

private theorem enat_eq_one_of_le_of_pos (a : ℕ∞) (ha : a ≤ 1) (hPos : 0 < a) : a = 1 :=
  le_antisymm ha (Order.one_le_iff_ne_zero.mpr (ne_of_gt hPos))

attribute [local instance] specializationOrder

private theorem properClosedSupport_finite {Y : Scheme.{0}} [IsIntegral Y]
    [IsNoetherian Y] (hDim : topologicalKrullDim Y ≤ 1)
    {Z : Set Y} (hZ : IsClosed Z) (hProper : Z ≠ Set.univ) : Z.Finite := by
  let _ : QuasiSober Z := (Topology.IsClosedEmbedding.subtypeVal hZ).quasiSober
  have hf := NoetherianSpace.finite_coheight_one_of_closure_ne_univ
    (show closure Z ≠ Set.univ by rwa [hZ.closure_eq])
  refine hf.subset fun x hx => ⟨hx, ?_⟩
  have hGeneric : x ≠ genericPoint ↥Y := by
    rintro rfl
    apply hProper
    exact Set.eq_univ_of_univ_subset (by
      rw [← genericPoint_closure ↥Y]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx) hZ)
  have hCo (y : Y) : coheight y ≤ 1 := by
    have h := coheight_le_krullDim y
    rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥Y))] at h
    exact WithBot.coe_le_coe.mp (h.trans hDim)
  have hlt : x < genericPoint ↥Y := lt_of_le_of_ne (genericPoint_specializes x) hGeneric
  have hPos := coheight_strictAnti hlt ((hCo _).trans_lt (by norm_num : (1 : ℕ∞) < ⊤))
  exact enat_eq_one_of_le_of_pos _ (hCo x) (zero_le.trans_lt hPos)


private theorem outside_closed {Y : Scheme.{0}} [IsIntegral Y]
    (hDim : topologicalKrullDim Y ≤ 1) {Z : Set Y} (hZ : IsClosed Z) (hProper : Z ≠ Set.univ)
    {x : Y} (hx : x ∈ Z) : IsClosed ({x} : Set Y) := by
  have hd : Order.krullDim ↥Y ≤ 1 := by
    rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥Y))]
    exact hDim
  have hnMax : ¬ IsMax x := by
    intro hmax
    have he : x = genericPoint ↥Y :=
      le_antisymm (genericPoint_specializes x) (hmax (genericPoint_specializes x))
    apply hProper
    apply Set.eq_univ_of_univ_subset
    rw [← genericPoint_closure ↥Y, ← he]
    exact closure_minimal (Set.singleton_subset_iff.mpr hx) hZ
  have hMin : IsMin x := ((Order.krullDim_le_one_iff.mp hd) x).resolve_right hnMax
  apply closure_eq_iff_isClosed.mp
  refine Set.Subset.antisymm (fun w hw => ?_) subset_closure
  have hwx : w ≤ x := specializes_iff_mem_closure.mpr hw
  exact Set.mem_singleton_iff.mpr (le_antisymm hwx (hMin hwx))

private theorem special_ground (i : Fin 3) : specialPoint K i ≫ π = 𝟙 _ := by
  have hs (b : Bool) (x : K) : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x)) ≫
      linePolynomialChart K b ≫ π = 𝟙 _ := by
    rw [linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact Polynomial.eval_C
  fin_cases i
  · exact (Category.assoc _ _ _).trans (hs false 0)
  · exact (Category.assoc _ _ _).trans (hs false 1)
  · exact (Category.assoc _ _ _).trans (hs true 0)

/-- A finite ordered boundary of rational points, including the three standard points. -/
structure Boundary (K : Type) [Field K] where
  size : ℕ
  stable : 3 ≤ size
  marks : Fin size → (Spec (CommRingCat.of K) ⟶ projectiveLine K)
  ground : ∀ i, marks i ≫ lineStructureMorphism K = 𝟙 _
  disjoint : _root_.Pairwise fun i j => Disjoint (Set.range (marks i)) (Set.range (marks j))
  complement : (projectiveLine K).Opens
  nonempty : (complement : Set (projectiveLine K)).Nonempty
  support : (complement : Set (projectiveLine K))ᶜ =
    Set.range (fun i => marks i (closedPoint K))
  anchors : ∀ i, specialPoint K i (closedPoint K) ∉ complement

set_option maxHeartbeats 1500000 in
-- Index the union of the bad locus, the prescribed values, and three distinct rational points.
/-- Shrink a nonempty open of the geometric projective line, avoiding any prescribed
finite set of closed points. The entire complement is labelled without repetitions. -/
theorem finite_boundary [IsAlgClosed K] (U : (projectiveLine K).Opens) (hu : (U : Set L).Nonempty)
    (T : Set L) (ht : T.Finite) (hc : ∀ x ∈ T, IsClosed ({x} : Set L)) :
    ∃ B : Boundary K, B.complement ≤ U ∧ ∀ x ∈ T, x ∉ B.complement := by
  classical
  let : IsIntegral L := WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  let : IsProper π := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsLocallyNoetherian L := LocallyOfFiniteType.isLocallyNoetherian π
  let : CompactSpace L := QuasiCompact.compactSpace_of_compactSpace π
  let : IsNoetherian L := ⟨⟩
  let a := fun i => specialPoint K i (closedPoint K)
  have ha : Function.Injective a := by
    intro i j h
    by_contra hne
    exact Set.disjoint_left.mp (specialPoints_pairwise_disjoint K hne)
      (Set.mem_range_self (closedPoint K)) ⟨closedPoint K,h.symm⟩
  have haC (i) : IsClosed ({a i} : Set L) := by
    let : IsClosedImmersion (specialPoint K i) :=
      isClosedImmersion_of_comp_eq_id π _ (special_ground i)
    have he : Set.range (specialPoint K i) = {a i} := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact congrArg (specialPoint K i) (Subsingleton.elim y (closedPoint K))
      · rintro rfl
        exact Set.mem_range_self _
    rw [← he]
    exact (specialPoint K i).isClosedEmbedding.isClosed_range
  have hproper : (U : Set L)ᶜ ≠ Set.univ := by
    obtain ⟨x,hx⟩ := hu
    exact fun he => (show x ∈ (U : Set L)ᶜ from he.symm ▸ Set.mem_univ x) hx
  let S := (U : Set L)ᶜ ∪ T ∪ Set.range a
  have hS : S.Finite := by
    have hh := properClosedSupport_finite (line_dimension K).le U.isOpen.isClosed_compl hproper
    exact (hh.union ht).union (Set.finite_range a)
  have hSC : ∀ x ∈ S, IsClosed ({x} : Set L) := by
    rintro x ((h | h) | ⟨i, rfl⟩)
    · exact outside_closed (line_dimension K).le U.isOpen.isClosed_compl hproper h
    · exact hc x h
    · exact haC i
  have hclosed : IsClosed S := by
    rw [← S.biUnion_of_singleton]
    exact hS.isClosed_biUnion hSC
  let W : (projectiveLine K).Opens := ⟨Sᶜ, hclosed.isOpen_compl⟩
  obtain ⟨p,_,hp⟩ :=
    exists_actualIntegralCurve_rationalPoint_outside_finite_closed π (line_dimension K) hS hSC
  let : Fintype S := hS.fintype
  let e := (Fintype.equivFin S).symm
  let s (i) := pointOfClosedPoint π (e i).val (hSC _ (e i).property)
  have hs (i) (x : k) : s i x = (e i).val := pointOfClosedPoint_apply _ _ _ _
  have h₃ : 3 ≤ Fintype.card S := by
    let j : Fin 3 → S := fun i => ⟨a i, Or.inr (Set.mem_range_self i)⟩
    have hj : Function.Injective j := fun _ _ h => ha (congrArg Subtype.val h)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hj
  have hd : _root_.Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j)) := by
    intro i j h
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,he⟩
    rw [hs, hs] at he
    exact h (e.injective (Subtype.ext he.symm))
  have hsup : (W : Set L)ᶜ = Set.range (fun i => s i (closedPoint K)) := by
    change (Sᶜ)ᶜ = _
    rw [compl_compl]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i,(hs _ _).trans (congrArg Subtype.val hi)⟩
    · rintro ⟨i,rfl⟩
      exact (congrArg (fun y => y ∈ S) (hs i (closedPoint K))).mpr (e i).property
  refine ⟨⟨Fintype.card S, h₃, s, fun i => pointOfClosedPoint_comp _ _ _,
    hd, W, ⟨_,hp⟩, hsup, fun i h => h (Or.inr (Set.mem_range_self i))⟩, ?_, ?_⟩
  · exact fun _ h => not_not.mp (fun hn => h (Or.inl (Or.inl hn)))
  · exact fun _ h hn => hn (Or.inl (Or.inr h))

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
