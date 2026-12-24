import Papers.WP.Proof.AlgebraicGeometry.ActualPowerChartCoordinates
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Data.Nat.Factorial.Basic

/-! Compactness of the actual target and finite type of the
coefficient morphism bound the degrees needed to distinguish Proj maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization HomogeneousIdeal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (G : ℕ → Submodule R A) [GradedAlgebra G]

private abbrev scalars (s : A) : R →+* Away G s :=
  (fromZeroRingHom G _).comp (algebraMap R (G 0))

local instance finiteDegreeDetectionChartAlgebra (s : A) : Algebra R (Away G s) :=
  (scalars G s).toAlgebra

private theorem chartFiniteType [LocallyOfFiniteType (gradedProjToCoefficients G)]
    {d : ℕ} {s : A} (hs : s ∈ G d) (hd : 0 < d) :
    (scalars G s).FiniteType := by
  have e : Proj.awayι G s hs hd ≫ gradedProjToCoefficients G =
      Spec.map (CommRingCat.ofHom (scalars G s)) := by
    rw [gradedProjToCoefficients, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (scalars G s))).mp
  rw [← e]
  infer_instance

private theorem exists_highChart (m : ℕ) (x : Proj G) :
    ∃ (d : ℕ) (s : A), m ≤ d ∧ 0 < d ∧ s ∈ G d ∧ x ∈ Proj.basicOpen G s := by
  let U := Proj.affineOpenCover G
  let i := U.idx x
  have hx : x ∈ (Proj.awayι G i.2.val i.2.property i.1.property).opensRange :=
    U.covers x
  rw [Proj.opensRange_awayι] at hx
  refine ⟨(m + 1) • i.1.val, i.2.val ^ (m + 1), ?_, ?_,
    SetLike.pow_mem_graded _ i.2.property, ?_⟩
  · rw [smul_eq_mul]
    exact (Nat.le_succ m).trans (Nat.le_mul_of_pos_right _ i.1.property)
  · rw [smul_eq_mul]
    exact Nat.mul_pos (Nat.succ_pos _) i.1.property
  · rwa [Proj.basicOpen_pow _ _ _ (Nat.succ_pos _)]

private theorem commonExponent {D d n : ℕ} (hd : 0 < d) (h : (n + 1) * d ≤ D) :
    ∃ k : ℕ, n ≤ k ∧ (k + 1) • d = Nat.factorial D := by
  have hdD : d ≤ D := (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans h
  obtain ⟨l, hl⟩ := Nat.dvd_factorial hd hdD
  have he : (n + 1) * d ≤ l * d := by
    rw [Nat.mul_comm l d, ← hl]
    exact h.trans (Nat.self_le_factorial _)
  have hn := Nat.le_of_mul_le_mul_right he hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (ne_of_gt ((Nat.succ_pos n).trans_le hn))
  refine ⟨k, Nat.le_of_succ_le_succ hn, ?_⟩
  rw [smul_eq_mul, Nat.mul_comm, ← hl]

/-- A finite cover by positive charts, each embedded by the ratios of
any spanning family in the same fixed degree. -/
def actualProjHasClosedCoordinateCover (N : ℕ) : Prop :=
  ∃ (I : Type) (_ : Finite I) (d k : I → ℕ) (s : I → A) (hs : ∀ i, s i ∈ G (d i)),
    (∀ i, 0 < d i) ∧ (∀ i, 0 < k i) ∧ (∀ i, k i • d i = N) ∧
    (∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (s i)) ∧
    (∀ i {ι : Type} (v : ι → G (k i • d i)), Submodule.span R (Set.range v) = ⊤ →
      IsClosedImmersion (actualPowerChartCoordinates (hs i) (k i) v)) ∧
    ∀ i, Function.Surjective (MvPolynomial.aeval (R := R) (fun x : G (k i • d i) =>
      Away.mk G (hs i) (k i) x.val x.property))

set_option maxHeartbeats 1600000 in
-- Choose all bounds before introducing the varying source of the scheme morphisms.
/-- For any lower cutoff, a single homogeneous degree suffices to
distinguish morphisms into the same quasi-compact finite-type Proj.
The bound is independent of the source and both graded ring maps. -/
theorem exists_actualGradedChartMorphism_singleDegree [CompactSpace (Proj G)]
    [LocallyOfFiniteType (gradedProjToCoefficients G)] (m : ℕ) :
    ∃ N : ℕ, m ≤ N ∧ (∀ M, N ≤ M → actualProjHasClosedCoordinateCover G M.factorial) ∧
      ∀ {B σ : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
        {H : ℕ → σ} [GradedRing H] (f g : G →+*ᵍ H)
        {p q : Proj H ⟶ Proj G}
        (_ : ActualGradedChartMorphism f p) (_ : ActualGradedChartMorphism g q),
        (∀ r, f (algebraMap R A r) = g (algebraMap R A r)) →
        (∀ a ∈ G N, f a = g a) →
        p = q := by
  classical
  choose d s _ hd hs hcov using exists_highChart G m
  let U (x : Proj G) := Proj.basicOpen G (s x)
  have hu : Set.univ ⊆ ⋃ x, (U x : Set (Proj G)) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hcov x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set (Proj G)))
    (fun x => (U x).isOpen) hu
  choose n hall using fun x : Proj G =>
    exists_actualProjChart_commonPower (hs x) (hd x) (chartFiniteType G (hs x) (hd x))
  choose l hl using fun x : Proj G =>
    exists_actualProjChart_surjectiveCoordinates (hs x) (chartFiniteType G (hs x) (hd x))
  let E (x : Proj G) := (max (n x) (l x) + 1) * d x
  let D := max m (t.sup E)
  choose k hk hdeg using fun i : t => commonExponent (hd i) (n := max (n i) (l i))
    (show E i ≤ D from (Finset.le_sup (f := E) i.property).trans (le_max_right _ _))
  let z (i : t) := s i ^ (k i + 1)
  have hz (i : t) : z i ∈ G ((k i + 1) • d i) :=
    SetLike.pow_mem_graded _ (hs i)
  have hpos (i : t) : 0 < (k i + 1) • d i := by
    rw [smul_eq_mul]
    exact Nat.mul_pos (Nat.succ_pos _) (hd i)
  refine ⟨Nat.factorial D, (le_max_left _ _).trans (Nat.self_le_factorial D), ?_, ?_⟩
  · intro M hM
    choose r hr hrdeg using fun i : t => commonExponent (hd i) (n := max (n i) (l i))
      (show E i ≤ M from (Finset.le_sup (f := E) i.property).trans
        ((le_max_right _ _).trans ((Nat.self_le_factorial D).trans hM)))
    refine ⟨t, inferInstance, fun i => d i, fun i => r i + 1, fun i => s i,
      fun i => hs i, fun i => hd i, fun _ => Nat.succ_pos _, hrdeg, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact ⟨⟨y, hy⟩, hxy⟩
    · intro i ι v hv
      exact IsClosedImmersion.spec_of_surjective _
        (hl i (r i + 1) ((max_le_iff.mp (hr i)).2.trans (Nat.le_succ _)) v hv)
    · intro i
      exact hl i (r i + 1) ((max_le_iff.mp (hr i)).2.trans (Nat.le_succ _)) id (by simp)
  intro B σ _ _ _ H _ f g p q hf hg hR h
  let W (i : t) := Proj.awayι H (f (z i)) (f.map_mem (hz i)) (hpos i)
  have hW (y : Proj H) : ∃ i : t, y ∈ Set.range (W i) := by
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (p y)))
    refine ⟨⟨x, hx⟩, ?_⟩
    let i : t := ⟨x, hx⟩
    change y ∈ (Proj.awayι H (f (z i)) (f.map_mem (hz i)) (hpos i)).opensRange
    rw [Proj.opensRange_awayι, ← hf.opens (z i) (hz i) (hpos i)]
    change p y ∈ Proj.basicOpen G (s i ^ (k i + 1))
    rw [Proj.basicOpen_pow _ _ _ (Nat.succ_pos _)]
    exact hy
  let V : (Proj H).OpenCover := Scheme.Cover.mkOfCovers t
    (fun i => Spec (CommRingCat.of (Away H (f (z i))))) W hW (fun _ => inferInstance)
  apply V.hom_ext
  intro i
  let j : t := i
  refine hall j.val (k j) (max_le_iff.mp (hk j)).1 f g hf hg hR ?_
  rw [hdeg j]
  exact h

/-- In particular the ordinary Proj maps are detected at one degree. -/
theorem exists_actualProj_singleDegree [CompactSpace (Proj G)]
    [LocallyOfFiniteType (gradedProjToCoefficients G)] (m : ℕ) :
    ∃ N : ℕ, m ≤ N ∧
      ∀ {B σ : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
        {H : ℕ → σ} [GradedRing H] (f g : G →+*ᵍ H)
        (hf : irrelevant H ≤ (irrelevant G).map f) (hg : irrelevant H ≤ (irrelevant G).map g),
        (∀ r, f (algebraMap R A r) = g (algebraMap R A r)) →
        (∀ a ∈ G N, f a = g a) →
        Proj.map f hf = Proj.map g hg := by
  obtain ⟨N, hN, _, h⟩ := exists_actualGradedChartMorphism_singleDegree G m
  refine ⟨N, hN, ?_⟩
  intro B σ _ _ _ H _ f g hf hg
  exact h f g (actualGradedChartMorphism_map f hf) (actualGradedChartMorphism_map g hg)

end WP.AlgebraicGeometry.MarkedCurves
