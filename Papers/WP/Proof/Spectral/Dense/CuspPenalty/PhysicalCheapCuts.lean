import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CheapRegion
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedRootedShape
import Papers.WP.Proof.RandomGeometry.ShortCurveTopologicalBound

/-! Cheap actual marked geodesic regions and the exhaustive original
ranges of their physical parameters (R.3)–(R.4). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators Classical

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.RandomGeometry

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ}

/-- A proper geometric region recorded as its actual multicurve on X
together with the distinguished component. Each original cuff has one
side in the region. All complementary components are stable by T. -/
structure MarkedPenaltyCut (X : G.Moduli g n (fun _ => 0)) where
  rank : ℕ
  rank_pos : 1 ≤ rank
  orbit : T.Orbit g n rank
  geodesics : Fin rank → H.Primitive g n X
  orbit_mem : T.orbitMem orbit X geodesics
  centre : Fin (T.cut orbit).components
  centre_side : ∀ e : Fin rank, ∃! b : Fin 2, (T.cut orbit).edgeVertex (e,b)=centre

namespace MarkedPenaltyCut

variable {T} {X : G.Moduli g n (fun _ => 0)} (A : MarkedPenaltyCut T X)
def genus : ℕ := (T.cut A.orbit).genus A.centre
def cusps : ℕ := CutGraphData.cuspCount (T.cut A.orbit) A.centre
def leaves : ℕ := (planarOneBoundary (T.cut A.orbit) A.centre).card
def twoBoundaries : ℕ := (planarTwoBoundaries (T.cut A.orbit) A.centre).card
def otherBranches : ℕ := (positiveComplement (T.cut A.orbit) A.centre).card
def perimeter : ℝ := ∑ i,H.length (A.geodesics i)

def area : ℝ :=
  2*Real.pi*((reducedCutComplexity (T.cut A.orbit) A.centre:ℝ)+A.cusps)

def ratio (β : ℝ) : ℝ := (A.perimeter+β*A.cusps)/A.area

theorem area_pos : 0 < A.area := by
  have hs := T.cut_stable A.orbit A.centre
  rw [CutGraphData.boundaryCount_eq] at hs
  have hh : (0:ℤ) < reducedCutComplexity (T.cut A.orbit) A.centre + A.cusps := by
    unfold reducedCutComplexity cusps Stable at *
    omega
  exact mul_pos (by positivity) (by exact_mod_cast hh)

theorem perimeter_nonneg : 0 ≤ A.perimeter :=
  Finset.sum_nonneg (fun i _ => (H.length_pos (A.geodesics i)).le)

theorem finite_ranges : A.rank ≤ 3*g+n-3 ∧ A.genus ≤ g ∧
    A.leaves ≤ A.rank ∧ A.twoBoundaries ≤ A.rank ∧ A.otherBranches ≤ A.rank := by
  let D := T.cut A.orbit
  let I := positiveComplement D A.centre
  let p := ∑ j ∈ I, CutGraphData.degree D j
  have hp : I.card ≤ p := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
      (Finset.sum_le_sum (s:=I) (fun j _ => CutGraphData.degree_pos D A.rank_pos (T.cut_connected A.orbit) j))
  have rEq : A.rank = A.leaves+2*A.twoBoundaries+p :=
    (actual_complement_euler T A.orbit A.centre A.rank_pos A.centre_side).1
  have gEq : g + (A.leaves+A.twoBoundaries+I.card) = A.genus + (∑ j ∈ I, D.genus j) + A.rank :=
    (actual_complement_euler T A.orbit A.centre A.rank_pos A.centre_side).2.1
  have hr := D.edges_le (T.cut_stable A.orbit) (T.cut_euler A.orbit)
  change A.rank ≤ 3*g+n-3 ∧ A.genus ≤ g ∧ A.leaves ≤ A.rank ∧ A.twoBoundaries ≤ A.rank ∧ I.card ≤ A.rank
  omega

/-- Both the original area numerator and the actual total length cutoff
of (R.3) are retained in the finite counts. -/
theorem cheap_sector (β u : ℝ) (hu : 0 < u) (hβu : 4*Real.pi*u ≤ β) (hA : A.ratio β ≤ u) :
    let θ := 2*Real.pi*u/(β-2*Real.pi*u)
    1 ≤ complexity A.genus A.rank ∧
      θ ∈ Icc (0:ℝ) 1 ∧ A.perimeter ≤ 4*Real.pi*u*(complexity A.genus A.rank:ℝ) ∧
      ∃ c : PenaltySectorRoots (T.cut A.orbit) A.genus A.leaves A.twoBoundaries A.otherBranches θ,
        c.val=A.centre := by
  dsimp only
  have hcheap := (div_le_iff₀ A.area_pos).mp hA
  have h0 := actual_cheap_region_topology T A.orbit A.centre A.centre_side A.perimeter β u
    A.perimeter_nonneg hu hβu hcheap
  obtain ⟨hd,ha,hL,hθ,_⟩ := h0
  have hdeg := degree_of_one_incidence (T.cut A.orbit) A.centre A.centre_side
  have hC : (complexity A.genus A.rank:ℤ)=reducedCutComplexity (T.cut A.orbit) A.centre := by
    unfold complexity reducedCutComplexity genus
    rw [hdeg]
    unfold reducedCutComplexity at hd
    rw [hdeg] at hd
    omega
  have hC' : (complexity A.genus A.rank:ℝ)=(reducedCutComplexity (T.cut A.orbit) A.centre:ℝ) := by
    exact_mod_cast hC
  have hdt : 1 ≤ complexity A.genus A.rank := by rw [←hC] at hd; exact_mod_cast hd
  refine ⟨hdt,⟨div_nonneg (by positivity) (by nlinarith [Real.pi_pos]),hθ⟩,
    by simpa only [hC'] using hL,?_⟩
  refine ⟨⟨A.centre,rfl,?_,A.centre_side,rfl,rfl,rfl⟩,rfl⟩
  have hcusp : ((T.cut A.orbit).cuspSet {A.centre}).card = A.cusps := by
    unfold MulticurveCutData.cuspSet cusps CutGraphData.cuspCount
    rw [Fintype.card_subtype]
    congr 1
    ext j
    simp
  rw [hcusp]
  apply Nat.le_floor
  simpa only [hC',cusps] using ha

/-- A cheap cut with at most two cuffs and a positive complement
belongs to precisely one of the original four rows, within its
necessary central-genus range. -/
theorem small_boundary_ranges (hr : A.rank ≤ 2) (hw : 1 ≤ A.otherBranches)
    (hd : 1 ≤ complexity A.genus A.rank) :
    1 ≤ A.genus ∧ A.twoBoundaries=0 ∧
      ((A.rank=1 ∧ A.leaves=0 ∧ A.otherBranches=1 ∧ A.genus≤g-1) ∨
       (A.rank=2 ∧ A.leaves=1 ∧ A.otherBranches=1 ∧ A.genus≤g-1) ∨
       (A.rank=2 ∧ A.leaves=0 ∧ A.otherBranches=1 ∧ A.genus≤g-2) ∨
       (A.rank=2 ∧ A.leaves=0 ∧ A.otherBranches=2 ∧ A.genus≤g-2)) := by
  let D := T.cut A.orbit
  let I := positiveComplement D A.centre
  let p := ∑ j ∈ I, CutGraphData.degree D j
  let h := D.genus A.centre
  have hI : I.Nonempty := Finset.card_pos.mp hw
  have hd' : 1 ≤ reducedCutComplexity D A.centre := by
    rw [reducedCutComplexity,degree_of_one_incidence D A.centre A.centre_side]
    change 1 ≤ complexity h A.rank at hd
    unfold complexity at hd
    omega
  have hRows := actual_small_boundary_rows T A.orbit A.centre A.rank_pos hr A.centre_side hd' hI
  change 1 ≤ A.genus ∧ A.twoBoundaries=0 ∧
    ((A.rank=1 ∧ A.leaves=0 ∧ p=1 ∧ A.otherBranches=1) ∨
     (A.rank=2 ∧ A.leaves=1 ∧ p=1 ∧ A.otherBranches=1) ∨
     (A.rank=2 ∧ A.leaves=0 ∧ p=2 ∧ A.otherBranches=1) ∨
     (A.rank=2 ∧ A.leaves=0 ∧ p=2 ∧ A.otherBranches=2)) at hRows
  have hEq := actual_complement_euler T A.orbit A.centre A.rank_pos A.centre_side
  have he : A.rank=A.leaves+2*A.twoBoundaries+p := hEq.1
  have hp : p ≤ 2 := by omega
  have hG : I.card ≤ ∑ j ∈ I,D.genus j := by
    calc
      I.card = ∑ _j ∈ I, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hpj := Finset.single_le_sum (s:=I) (f:=CutGraphData.degree D)
          (fun _ _ => Nat.zero_le _) hj
        have hD := hEq.2.2.2.2.1 j hj
        change (1:ℤ) ≤ 2*(D.genus j:ℤ)-2+CutGraphData.degree D j at hD
        change CutGraphData.degree D j ≤ p at hpj
        omega
  have hgEq : g+(A.leaves+A.twoBoundaries+I.card)=
      A.genus+(∑ j∈I,D.genus j)+A.rank := hEq.2.1
  have hv := hRows.2.1
  have hhp : A.genus+p ≤ g := by omega
  refine ⟨hRows.1,hv,?_⟩
  rcases hRows.2.2 with hr|hr|hr|hr <;> omega

/-- The exceptional w=0 family has the original h=g−v and d=2g−2+l,
with one cuff per planar leaf and two per planar two-boundary branch. -/
theorem no_complement_ranges (hg : 1 ≤ g) (hw : A.otherBranches=0) :
    A.rank=A.leaves+2*A.twoBoundaries ∧ A.genus=g-A.twoBoundaries ∧ A.twoBoundaries≤g ∧
    complexity A.genus A.rank=2*g-2+A.leaves := by
  have hI : positiveComplement (T.cut A.orbit) A.centre=∅ := Finset.card_eq_zero.mp hw
  obtain ⟨hr,h⟩ := actual_no_positive_complement_topology T A.orbit A.centre A.rank_pos A.centre_side hI
  change A.rank=A.leaves+2*A.twoBoundaries at hr
  have hh : g=A.genus+A.twoBoundaries := h.1
  refine ⟨hr,by omega,by omega,?_⟩
  unfold complexity
  omega

end MarkedPenaltyCut
end WP.V5.DenseGeometry
