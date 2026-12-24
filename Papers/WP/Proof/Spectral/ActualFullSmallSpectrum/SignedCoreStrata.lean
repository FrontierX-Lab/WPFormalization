import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.SeparatedSphereCover
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Data.Nat.Find

/-! Signed canonical cores yield the actual Euler strata through disjoint
interior areas, stability under containment, and regular closedness. -/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal BigOperators

namespace WP.V5.Spectral.Classical

private abbrev unitSphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

private theorem regularClosed_eq_of_subset_of_area_eq
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {P Q : Set X}
    (hP : IsClosed P) (hQ : closure (interior Q) = Q) (hPQ : P ⊆ Q)
    (hFinite : μ P ≠ ⊤) (hArea : μ P = μ Q) : P = Q := by
  have hZero : μ (Q \ P) = 0 := by
    rw [measure_sdiff hPQ hP.measurableSet.nullMeasurableSet hFinite, hArea, tsub_self]
  have hOp : IsOpen (interior Q \ P) := isOpen_interior.sdiff hP
  have hSub : interior Q \ P ⊆ Q \ P := sdiff_subset_sdiff_left interior_subset
  have hZ : μ (interior Q \ P) = 0 :=
    le_antisymm ((measure_mono hSub).trans_eq hZero) bot_le
  have hEmpty := (hOp.measure_eq_zero_iff μ).mp hZ
  have hInt : interior Q ⊆ P := sdiff_eq_empty.mp hEmpty
  exact Subset.antisymm hPQ (hQ ▸ closure_minimal hInt hP)

/-- Finite measured input for the signed-core dimension argument. The cores
may meet along their boundaries. The interior area identities give the
Euler bound, and local inclusions give equal cores on each fixed stratum. -/
theorem dimension_le_of_signed_core_family
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure]
    {d N : ℕ} {c : ℝ} (hc : 0 < c) (hTotal : μ univ = ENNReal.ofReal (c * (N : ℝ)))
    (P M : unitSphere d → Set X) (p m : unitSphere d → ℕ)
    (hPClosed : ∀ x, closure (interior (P x)) = P x)
    (hMClosed : ∀ x, closure (interior (M x)) = M x)
    (hPArea : ∀ x, μ (P x) = ENNReal.ofReal (c * (p x : ℝ)))
    (hMArea : ∀ x, μ (M x) = ENNReal.ofReal (c * (m x : ℝ)))
    (hPInterior : ∀ x, μ (interior (P x)) = μ (P x))
    (hMInterior : ∀ x, μ (interior (M x)) = μ (M x))
    (hDisj : ∀ x, Disjoint (interior (P x)) (interior (M x)))
    (hSwap : ∀ x, P (euclideanUnitSphereAntipode x) = M x ∧ M (euclideanUnitSphereAntipode x) = P x)
    (hPos : ∀ x, 0 < p x + m x)
    (hLocal : ∀ x, ∀ᶠ y in 𝓝 x, P x ⊆ P y ∧ M x ⊆ M y) :
    d ≤ N := by
  let j := @euclideanUnitSphereAntipode d
  have heuler {a b : ℕ} (h : ENNReal.ofReal (c * (a : ℝ)) ≤ ENNReal.ofReal (c * (b : ℝ))) :
      a ≤ b := by
    have hab := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    exact_mod_cast (le_of_mul_le_mul_left hab hc)
  have hBound (x : unitSphere d) : p x + m x ≤ N := by
    apply heuler
    have hle := measure_mono (subset_univ (interior (P x) ∪ interior (M x))) (μ := μ)
    rw [measure_union (hDisj x) isOpen_interior.measurableSet, hPInterior, hMInterior,
      hPArea, hMArea, hTotal] at hle
    rw [Nat.cast_add, mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact hle
  let S (x : unitSphere d) : Fin N := ⟨p x + m x - 1, by have := hBound x; have := hPos x; omega⟩
  let L (x : unitSphere d) := (P x, M x)
  have hSwapCount (x : unitSphere d) : p (j x) = m x ∧ m (j x) = p x := by
    have hP : ENNReal.ofReal (c * (p (j x) : ℝ)) = ENNReal.ofReal (c * (m x : ℝ)) := by
      rw [← hPArea, ← hMArea, (hSwap x).1]
    have hM : ENNReal.ofReal (c * (m (j x) : ℝ)) = ENNReal.ofReal (c * (p x : ℝ)) := by
      rw [← hMArea, ← hPArea, (hSwap x).2]
    exact ⟨le_antisymm (heuler hP.le) (heuler hP.ge), le_antisymm (heuler hM.le) (heuler hM.ge)⟩
  have hS (x : unitSphere d) : S (j x) = S x := by
    apply Fin.ext
    change p (j x) + m (j x) - 1 = p x + m x - 1
    rw [(hSwapCount x).1, (hSwapCount x).2, add_comm (m x)]
  have hLabel (x : unitSphere d) : L (j x) ≠ L x := by
    intro he
    have hev : M x = P x := (hSwap x).1.symm.trans (congrArg Prod.fst he)
    have hEmpty : interior (P x) = ∅ := disjoint_self.mp (by simpa only [hev] using hDisj x)
    have hPE : P x = ∅ := by rw [← hPClosed x, hEmpty, closure_empty]
    have hME : M x = ∅ := hev.trans hPE
    have hPZero : ENNReal.ofReal (c * (p x : ℝ)) ≤ ENNReal.ofReal (c * (0 : ℕ)) := by
      rw [← hPArea, hPE, measure_empty]
      exact bot_le
    have hMZero : ENNReal.ofReal (c * (m x : ℝ)) ≤ ENNReal.ofReal (c * (0 : ℕ)) := by
      rw [← hMArea, hME, measure_empty]
      exact bot_le
    have hp := heuler hPZero
    have hm := heuler hMZero
    have := hPos x
    omega
  have hStable (x : unitSphere d) : ∀ᶠ y in 𝓝 x, S y = S x → L y = L x := by
    filter_upwards [hLocal x] with y hy hSame
    have hp : p x ≤ p y := heuler (by rw [← hPArea, ← hPArea]; exact measure_mono hy.1)
    have hm : m x ≤ m y := heuler (by rw [← hMArea, ← hMArea]; exact measure_mono hy.2)
    have hRank := congrArg Fin.val hSame
    change p y + m y - 1 = p x + m x - 1 at hRank
    have hPX : p x = p y := by have := hPos x; have := hPos y; omega
    have hMX : m x = m y := by have := hPos x; have := hPos y; omega
    have hP : P x = P y := regularClosed_eq_of_subset_of_area_eq μ
      (hPClosed x ▸ isClosed_closure) (hPClosed y) hy.1
      (by rw [hPArea]; exact ENNReal.ofReal_ne_top) (by rw [hPArea, hPArea, hPX])
    have hM : M x = M y := regularClosed_eq_of_subset_of_area_eq μ
      (hMClosed x ▸ isClosed_closure) (hMClosed y) hy.2
      (by rw [hMArea]; exact ENNReal.ofReal_ne_top) (by rw [hMArea, hMArea, hMX])
    exact Prod.ext hP.symm hM.symm
  exact euclidean_unit_sphere_dimension_le_of_strata_labels S L hS hLabel hStable

/-- Each noncyclic sign component has a maximal quantized core, and only
finitely many such components occur. This gives the finite signed carrier
as the actual union of all its compact-domain hulls. -/
theorem exists_finite_quantized_core_union
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {N : ℕ} {c : ℝ}
    (hc : 0 < c) (hTotal : μ univ = ENNReal.ofReal (c * (N : ℝ)))
    {ι κ : Type*} (label : ι → κ) (Y : ι → Set X) (n : ι → ℕ)
    (hReg : ∀ i, closure (interior (Y i)) = Y i)
    (hArea : ∀ i, μ (Y i) = ENNReal.ofReal (c * (n i : ℝ)))
    (hAreaInt : ∀ i, μ (interior (Y i)) = μ (Y i))
    (hPos : ∀ i, 0 < n i)
    (hDisjoint : ∀ i j, label i ≠ label j → Disjoint (interior (Y i)) (interior (Y j)))
    (hDirected : ∀ i j, label i = label j →
      ∃ k, label k = label i ∧ Y i ⊆ Y k ∧ Y j ⊆ Y k) :
    let B := ⋃ i, Y i
    ∃ J : Finset ι, (⋃ i ∈ J, Y i) = B ∧ closure (interior B) = B ∧
      μ (interior B) = μ B ∧
      ∃ r : ℕ, μ B = ENNReal.ofReal (c * (r : ℝ)) ∧ (Nonempty ι → 0 < r) := by
  classical
  intro B
  let A := Set.range label
  let i₀ (j : A) : ι := j.property.choose
  have hi₀ (j : A) : label (i₀ j) = j.val := j.property.choose_spec
  have hFinArea : μ univ ≠ ⊤ := by rw [hTotal]; exact ENNReal.ofReal_ne_top
  have hEuler {a b : ℕ} (h : ENNReal.ofReal (c * (a : ℝ)) ≤ ENNReal.ofReal (c * (b : ℝ))) :
      a ≤ b := by
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    exact_mod_cast (le_of_mul_le_mul_left hle hc)
  have hJDisjoint : Pairwise (Disjoint on fun j : A => interior (Y (i₀ j))) := by
    intro a b hab
    apply hDisjoint
    rw [hi₀, hi₀]
    exact Subtype.val_injective.ne hab
  have hBound (i : ι) : n i ≤ N := by
    apply hEuler
    rw [← hArea, ← hTotal]
    exact measure_mono (subset_univ _)
  have hFinite : Set.Finite (univ : Set A) := by
    refine (Measure.finite_const_le_meas_of_disjoint_iUnion μ
      (ENNReal.ofReal_pos.mpr hc) (fun _ : A => isOpen_interior.measurableSet) hJDisjoint
      (ne_top_of_le_ne_top hFinArea (measure_mono (subset_univ _)))).subset ?_
    intro j _
    change ENNReal.ofReal c ≤ μ (interior (Y (i₀ j)))
    rw [hAreaInt, hArea]
    have hOne : (1 : ℝ) ≤ (n (i₀ j) : ℝ) := by exact_mod_cast hPos (i₀ j)
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hOne, hc])
  let : Finite A := Set.finite_univ_iff.mp hFinite
  let : Fintype A := Fintype.ofFinite A
  let Q (j : A) (v : ℕ) := ∃ i, label i = j.val ∧ n i = v
  let ν (j : A) := Nat.findGreatest (Q j) N
  have hν (j : A) : Q j (ν j) :=
    Nat.findGreatest_spec (hBound (i₀ j)) ⟨i₀ j, hi₀ j, rfl⟩
  choose i hi hn using hν
  have hMax (j : A) (k : ι) (hk : label k = j.val) : n k ≤ n (i j) := by
    rw [hn j]
    exact Nat.le_findGreatest (hBound k) ⟨k, hk, rfl⟩
  have hLargest (j : A) (k : ι) (hk : label k = j.val) : Y k ⊆ Y (i j) := by
    obtain ⟨w, hwl, hwk, hwi⟩ := hDirected k (i j) (hk.trans (hi j).symm)
    have hnle : n (i j) ≤ n w := hEuler (by rw [← hArea, ← hArea]; exact measure_mono hwi)
    have he : n (i j) = n w := le_antisymm hnle (hMax j w (hwl.trans hk))
    have hY : Y (i j) = Y w := regularClosed_eq_of_subset_of_area_eq μ
      (hReg (i j) ▸ isClosed_closure) (hReg w) hwi
      (ne_top_of_le_ne_top hFinArea (measure_mono (subset_univ _))) (by rw [hArea, hArea, he])
    exact hY ▸ hwk
  have hEq : (⋃ j : A, Y (i j)) = B := by
    apply Subset.antisymm
    · exact iUnion_subset fun j => subset_iUnion Y (i j)
    · intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      let j : A := ⟨label k, mem_range_self k⟩
      exact mem_iUnion.mpr ⟨j, hLargest j k rfl hk⟩
  let J := Finset.univ.image i
  have hCover : (⋃ k ∈ J, Y k) = B := by
    rw [← hEq]
    ext x
    simp [J]
  have hBClosed : IsClosed B := hEq ▸ isClosed_iUnion_of_finite
    (fun j : A => hReg (i j) ▸ isClosed_closure)
  have hBReg : closure (interior B) = B := by
    apply Subset.antisymm (closure_minimal interior_subset hBClosed)
    rw [← hEq]
    apply iUnion_subset
    intro j
    rw [← hReg (i j)]
    exact closure_mono (interior_mono (subset_iUnion (fun q : A => Y (i q)) j))
  have hDis : Pairwise (Disjoint on fun j : A => interior (Y (i j))) := by
    intro a b hab
    apply hDisjoint
    rw [hi, hi]
    exact Subtype.val_injective.ne hab
  let r := ∑ j : A, n (i j)
  have hSum : (∑ j : A, μ (Y (i j))) = ENNReal.ofReal (c * (r : ℝ)) := by
    simp_rw [hArea]
    rw [show (r : ℝ) = ∑ j : A, (n (i j) : ℝ) by exact Nat.cast_sum _ _,
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (by intro j _; positivity)]
  have hLo : ENNReal.ofReal (c * (r : ℝ)) ≤ μ (interior B) := by
    rw [← hSum]
    have hEqInt := measure_iUnion hDis (fun _ : A => isOpen_interior.measurableSet) (μ := μ)
    simp_rw [hAreaInt, tsum_fintype] at hEqInt
    rw [← hEqInt]
    exact measure_mono (iUnion_subset fun j : A => interior_mono (subset_iUnion Y (i j)))
  have hHi : μ B ≤ ENNReal.ofReal (c * (r : ℝ)) := by
    rw [← hEq, ← hSum]
    exact (measure_iUnion_le (μ := μ) (fun j : A => Y (i j))).trans_eq
      (tsum_fintype (fun j : A => μ (Y (i j))))
  have hAreaEq : μ B = ENNReal.ofReal (c * (r : ℝ)) :=
    le_antisymm hHi (hLo.trans (measure_mono interior_subset))
  refine ⟨J, hCover, hBReg, le_antisymm (measure_mono interior_subset) (hAreaEq.trans_le hLo),
    r, hAreaEq, ?_⟩
  rintro ⟨k⟩
  let j : A := ⟨label k, mem_range_self k⟩
  exact (hPos (i j)).trans_le (Finset.single_le_sum (fun q _ => Nat.zero_le (n (i q))) (Finset.mem_univ j))

/-- When the original signed carrier is witnessed by finitely many compact
domains, nearby parameters retain it. Joint continuity preserves the strict
sign uniformly on each compact witness. -/
theorem locally_contained_hull_of_finite_compact_sign_witnesses
    {T X ι : Type*} [TopologicalSpace T] [TopologicalSpace X]
    (f : T × X → ℝ) (hf : Continuous f) (t : T) (K Y : ι → Set X)
    (hK : ∀ i, IsCompact (K i))
    (J : Finset {i // ∀ z ∈ K i, 0 < f (t, z)})
    (hFin : (⋃ i ∈ J, Y i.val) = ⋃ i : {i // ∀ z ∈ K i, 0 < f (t, z)}, Y i.val) :
    ∀ᶠ u in 𝓝 t,
      (⋃ i : {i // ∀ z ∈ K i, 0 < f (t, z)}, Y i.val) ⊆
        ⋃ i : {i // ∀ z ∈ K i, 0 < f (u, z)}, Y i.val := by
  have hStable (i : {i // ∀ z ∈ K i, 0 < f (t, z)}) :
      ∀ᶠ u in 𝓝 t, ∀ z ∈ K i.val, 0 < f (u, z) := by
    apply (hK i.val).eventually_forall_of_forall_eventually
    intro z hz
    exact (isOpen_lt continuous_const hf).mem_nhds (i.property z hz)
  have hAll := (eventually_all_finset J).mpr (fun i _ => hStable i)
  filter_upwards [hAll] with u hu
  rw [← hFin]
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨hJi, hIz⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i.val, hu i hJi⟩, hIz⟩

end WP.V5.Spectral.Classical
