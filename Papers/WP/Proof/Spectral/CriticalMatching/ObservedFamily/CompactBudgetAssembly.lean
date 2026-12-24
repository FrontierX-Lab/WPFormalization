import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.PhysicalLocalFamily

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ObservedFamily
open Set Metric

/-- A finite open cover gives one common bound. This elementary compactness
lemma imposes no regularity on the final pointwise selections. -/
theorem compact_uniform_local_budget {K : Set ℝ} (hK : IsCompact K)
    (R : ℝ → ℝ → Prop)
    (hmono : ∀ x T U,T≤U → R x T → R x U)
    (hlocal : ∀ x∈K,∃ r T : ℝ,0<r ∧ 0<T ∧ ∀ y∈K,|y-x|<r → R y T) :
    ∃ T : ℝ,0<T ∧ ∀ x∈K,R x T := by
  classical
  choose r T hr hT hnear using fun x : K => hlocal x.val x.property
  have hcover : K ⊆ ⋃ x : K,ball x.val (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,by simpa only [mem_ball,dist_self] using hr ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x : K => ball x.val (r x))
    (fun _ => isOpen_ball) hcover
  let B := 1+∑ x∈s,T x
  have hB : 0<B := by
    dsimp only [B]
    have : 0≤∑ x∈s,T x := Finset.sum_nonneg (fun x _ => (hT x).le)
    linarith
  refine ⟨B,hB,?_⟩
  intro x hx
  obtain ⟨a,has,hxa⟩ := mem_iUnion₂.mp (hs hx)
  apply hmono x (T a) B
  · have hle : T a≤∑ y∈s,T y := Finset.single_le_sum (fun y _ => (hT y).le) has
    dsimp only [B]
    linarith
  · apply hnear a x hx
    simpa only [mem_ball,Real.dist_eq] using hxa

end WP.V5.Stage1.ObservedFamily
