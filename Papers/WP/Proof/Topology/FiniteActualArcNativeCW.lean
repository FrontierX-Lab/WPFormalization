import Papers.WP.Proof.Geometry.ActualFiniteCutNormalizedEdges
import Papers.WP.Proof.Geometry.FiniteNativeGraphCW
import Papers.WP.Proof.Geometry.SingleTwoCellFiniteCW

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric unitInterval _root_.Topology
open scoped Topology

namespace WP.Topology.FiniteActualArcs

/-- Finite cells are actual endpoint values and actual open-arc images. All native
closed/open fiber and separation hypotheses are mathematical inputs, not CW fields. -/
theorem exists_finite_actual_arc_cw {X α : Type} [TopologicalSpace X] [T2Space X] [Finite α]
    (B : Set X) (f : α → I → X) (next : α → α)
    (hcont : ∀ a, Continuous (f a)) (hjoin : ∀ a, f a 1 = f (next a) 0)
    (hself : ∀ a (s t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → f a s = f a t → s = t)
    (himages : ∀ a b (s t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → f a s = f b t →
      f a '' Ioo (0 : I) 1 = f b '' Ioo (0 : I) 1)
    (hno : ∀ a (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → f a t ∉ range (fun b => f b 0))
    (hcover : ⋃ a, range (f a) = B) :
    ∃ c : CWComplex B,
      (let _ : CWComplex B := c; RelCWComplex.Finite B) ∧
      (∀ n : ℕ, 2 ≤ n → IsEmpty (c.cell n)) ∧
      ∃ (v : range (fun a => f a 0) ≃ c.cell 0)
        (e : range (fun a => f a '' Ioo (0 : I) 1) ≃ c.cell 1),
        (∀ x : range (fun a => f a 0), c.map 0 (v x) ![] = x.val) ∧
        ∀ j : range (fun a => f a '' Ioo (0 : I) 1), ∀ t : I,
          c.map 1 (e j) ![2 * (t : ℝ) - 1] = f j.property.choose t := by
  classical
  let V := range (fun a => f a 0)
  let J := range (fun a => f a '' Ioo (0 : I) 1)
  let r (j : J) : α := j.property.choose
  have hr (j : J) : f (r j) '' Ioo (0 : I) 1 = j.val := j.property.choose_spec
  let v : V → X := Subtype.val
  let A (j : J) : I → X := f (r j)
  let _ : Finite V := Set.finite_range (fun a => f a 0)
  let _ : Finite J := Set.finite_range (fun a => f a '' Ioo (0 : I) 1)
  have hv : Function.Injective v := Subtype.val_injective
  have hc (j : J) : Continuous (A j) := hcont (r j)
  have hend (j : J) : A j 0 ∈ range v ∧ A j 1 ∈ range v := by
    constructor
    · exact ⟨⟨f (r j) 0, ⟨r j, rfl⟩⟩, rfl⟩
    · exact ⟨⟨f (r j) 1, ⟨next (r j), (hjoin (r j)).symm⟩⟩, rfl⟩
  have hfib (i j : J) (s t : I) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
      (he : A i s = A j t) : i = j ∧ s = t := by
    have hiJ : i = j := Subtype.ext ((hr i).symm.trans
      ((himages (r i) (r j) s t ht0 ht1 he).trans (hr j)))
    subst j
    exact ⟨rfl, hself (r i) s t ht0 ht1 he⟩
  have hno' (j : J) (t : I) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
      A j t ∉ range v := by
    rintro ⟨x, hx⟩
    apply hno (r j) t ht0 ht1
    have hx' : x.val = f (r j) t := hx
    rw [← hx']
    exact x.property
  have hcov : range v ∪ ⋃ j, range (A j) = B := by
    apply subset_antisymm
    · rintro x (⟨y, rfl⟩ | hx)
      · rw [← hcover]
        obtain ⟨a, ha⟩ := y.property
        exact mem_iUnion.mpr ⟨a, 0, ha⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hx
        rw [← hcover]
        exact mem_iUnion.mpr ⟨r j, t, rfl⟩
    · intro x hx
      rw [← hcover] at hx
      obtain ⟨a, s, rfl⟩ := mem_iUnion.mp hx
      by_cases hs0 : s = 0
      · subst s
        exact Or.inl ⟨⟨f a 0, ⟨a, rfl⟩⟩, rfl⟩
      by_cases hs1 : s = 1
      · subst s
        exact Or.inl ⟨⟨f a 1, ⟨next a, (hjoin a).symm⟩⟩, rfl⟩
      have hs : s ∈ Ioo (0 : I) 1 := by
        constructor
        · exact lt_of_le_of_ne (show (0 : I) ≤ s from s.property.1) (Ne.symm hs0)
        · exact lt_of_le_of_ne (show s ≤ (1 : I) from s.property.2) hs1
      let j : J := ⟨f a '' Ioo (0 : I) 1, ⟨a, rfl⟩⟩
      have hm : f a s ∈ f (r j) '' Ioo (0 : I) 1 := by
        rw [hr j]
        exact ⟨s, hs, rfl⟩
      obtain ⟨t, _ht, he⟩ := hm
      exact Or.inr (mem_iUnion.mpr ⟨j, t, he⟩)
  let c := FiniteNativeGraph.finiteNativeGraphCW B v A hv hc hend hfib hno' hcov
  refine ⟨c, FiniteNativeGraph.finiteNativeGraphCW_finite _ _ _ _ _ _ _ _ _, ?_,
    Equiv.refl _, Equiv.refl _, (fun _ => rfl), ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    change IsEmpty PEmpty
    infer_instance
  · intro j t
    exact FiniteNativeGraph.finiteNativeGraphCW_native _ _ _ _ _ _ _ _ _ j t

/-- The literal original characteristic evaluated on its proved actual arcs. -/
def projectArc {Y X α : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (A : Set Y) (arc : α → I → Y) (hArcA : ∀ a t, arc a t ∈ A) (q : C(A, X))
    (a : α) (t : I) : X := q ⟨arc a t, hArcA a t⟩

theorem continuous_projectArc {Y X α : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (A : Set Y) (arc : α → I → Y) (hArcA : ∀ a t, arc a t ∈ A) (q : C(A, X))
    (hc : ∀ a, Continuous (arc a)) (a : α) :
    Continuous (projectArc A arc hArcA q a) :=
  q.continuous.comp ((hc a).subtype_mk _)

/-- Exact endpoint exchange detects the open interval in both directions. -/
theorem interval_open_iff (Ψ : I ≃ₜ I) (h0 : Ψ 0 = 1) (h1 : Ψ 1 = 0) (t : I) :
    Ψ t ∈ Ioo (0 : I) 1 ↔ t ∈ Ioo (0 : I) 1 := by
  have hn (u : I) : u ∈ Ioo (0 : I) 1 ↔ u ≠ 0 ∧ u ≠ 1 := by
    constructor
    · intro hu
      exact ⟨ne_of_gt hu.1, ne_of_lt hu.2⟩
    · intro hu
      exact ⟨lt_of_le_of_ne (show (0 : I) ≤ u from u.property.1) hu.1.symm,
        lt_of_le_of_ne (show u ≤ (1 : I) from u.property.2) hu.2⟩
  have he0 : Ψ t = 0 ↔ t = 1 := by
    rw [← h1, Ψ.injective.eq_iff]
  have he1 : Ψ t = 1 ↔ t = 0 := by
    rw [← h0, Ψ.injective.eq_iff]
  rw [hn, hn]
  constructor
  · intro h
    exact ⟨fun ht => h.2 (he1.mpr ht), fun ht => h.1 (he0.mpr ht)⟩
  · intro h
    exact ⟨fun ht => h.2 (he0.mp ht), fun ht => h.1 (he1.mp ht)⟩

/-- A real interval transport identifies the entire actual open images. -/
theorem open_images_of_transport {X : Type*} (f g : I → X) (Ψ : I ≃ₜ I)
    (h0 : Ψ 0 = 1) (h1 : Ψ 1 = 0) (he : ∀ t, f (Ψ t) = g t) :
    f '' Ioo (0 : I) 1 = g '' Ioo (0 : I) 1 := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Ψ.symm u, ?_, ?_⟩
    · exact (interval_open_iff Ψ h0 h1 _).mp (by simpa using hu)
    · simpa only [Ψ.apply_symm_apply] using (he (Ψ.symm u)).symm
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Ψ u, (interval_open_iff Ψ h0 h1 u).mpr hu, he u⟩

/-- A genuine original disk quotient with singleton interior fibers attaches one
actual 2-cell to an already constructed actual finite native graph. -/
theorem exists_absolute_cw_from_disk {X : Type} [TopologicalSpace X] [T2Space X]
    (B : Set X) (b : CWComplex B)
    (hFin : let _ : CWComplex B := b; RelCWComplex.Finite B)
    (hdim : ∀ n : ℕ, 2 ≤ n → IsEmpty (b.cell n))
    (r : C(closedBall (0 : ℂ) 1, X)) (hSurj : Function.Surjective r)
    (hInt : ∀ x y : closedBall (0 : ℂ) 1, x.val ∈ ball 0 1 → r x = r y → x = y)
    (hB : r '' {x : closedBall (0 : ℂ) 1 | x.val ∈ sphere 0 1} = B) :
    ∃ χ : (Fin 2 → ℝ) → X,
      ContinuousOn χ (closedBall 0 1) ∧ BijOn χ (ball 0 1) Bᶜ ∧
      MapsTo χ (sphere 0 1) B ∧ χ '' closedBall 0 1 = univ ∧
      (∀ x : closedBall (0 : Fin 2 → ℝ) 1,
        χ x.val = r (WP.Topology.StandardPolygonDisk.complexPiDiskHomeomorph.symm x)) ∧
      ∃ c : CWComplex (univ : Set X),
        (let _ : CWComplex (univ : Set X) := c; RelCWComplex.Finite (univ : Set X)) ∧
        Nat.card (c.cell 2) = 1 ∧ (∀ n : ℕ, 3 ≤ n → IsEmpty (c.cell n)) ∧
        ∃ (v : b.cell 0 ≃ c.cell 0) (e : b.cell 1 ≃ c.cell 1) (k : c.cell 2),
          (∀ i x, c.map 0 (v i) x = b.map 0 i x) ∧
          (∀ i x, c.map 1 (e i) x = b.map 1 i x) ∧ ∀ x, c.map 2 k x = χ x := by
  classical
  let N := WP.Topology.StandardPolygonDisk.complexPiDiskHomeomorph
  let R : C(closedBall (0 : Fin 2 → ℝ) 1, X) :=
    ⟨fun x => r (N.symm x), r.continuous.comp N.symm.continuous⟩
  let χ (x : Fin 2 → ℝ) : X :=
    if hx : x ∈ closedBall 0 1 then R ⟨x, hx⟩ else R ⟨0, by simp⟩
  have hχ (x : Fin 2 → ℝ) (hx : x ∈ closedBall 0 1) : χ x = R ⟨x, hx⟩ :=
    dite_eq_left hx
  have hball (x : closedBall (0 : Fin 2 → ℝ) 1) :
      (N.symm x).val ∈ ball 0 1 ↔ x.val ∈ ball 0 1 := by
    simpa only [N, Homeomorph.apply_symm_apply] using
      (WP.Topology.StandardPolygonDisk.complexPiDiskHomeomorph_ball (N.symm x)).symm
  have hsphere (x : closedBall (0 : Fin 2 → ℝ) 1) :
      (N.symm x).val ∈ sphere 0 1 ↔ x.val ∈ sphere 0 1 := by
    simpa only [N, Homeomorph.apply_symm_apply] using
      (WP.Topology.StandardPolygonDisk.complexPiDiskHomeomorph_sphere (N.symm x)).symm
  have hinside (u : closedBall (0 : ℂ) 1) (hu : u.val ∈ ball 0 1) : r u ∉ B := by
    intro hru
    rw [← hB] at hru
    obtain ⟨v, hv, he⟩ := hru
    have huv := hInt u v hu he.symm
    have hu' : ‖u.val‖ < 1 := mem_ball_zero_iff.mp hu
    have hv' : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    rw [huv] at hu'
    exact hu'.ne hv'
  have houtside (u : closedBall (0 : ℂ) 1) (hu : r u ∉ B) : u.val ∈ ball 0 1 := by
    by_contra hn
    have hle : ‖u.val‖ ≤ 1 := mem_closedBall_zero_iff.mp u.property
    have hge : 1 ≤ ‖u.val‖ := le_of_not_gt (fun hh => hn (mem_ball_zero_iff.mpr hh))
    have hs : u.val ∈ sphere 0 1 := mem_sphere_zero_iff_norm.mpr (le_antisymm hle hge)
    exact hu (hB ▸ ⟨u, hs, rfl⟩)
  have hc : ContinuousOn χ (closedBall 0 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact R.continuous.congr (fun x => (hχ x.val x.property).symm)
  have hb : BijOn χ (ball 0 1) Bᶜ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [hχ x (ball_subset_closedBall hx)]
      exact hinside _ ((hball _).mpr hx)
    · intro x hx y hy he
      rw [hχ x (ball_subset_closedBall hx), hχ y (ball_subset_closedBall hy)] at he
      have hxy := hInt _ _ ((hball _).mpr hx) he
      exact congrArg Subtype.val (N.symm.injective hxy)
    · intro y hy
      obtain ⟨u, hu⟩ := hSurj y
      have hui : u.val ∈ ball 0 1 := houtside u (hu.symm ▸ hy)
      let x := N u
      have hxi : x.val ∈ ball 0 1 :=
        (WP.Topology.StandardPolygonDisk.complexPiDiskHomeomorph_ball u).mpr hui
      refine ⟨x.val, hxi, ?_⟩
      rw [hχ x.val x.property]
      change r (N.symm (N u)) = y
      rw [N.symm_apply_apply, hu]
  have hs : MapsTo χ (sphere 0 1) B := by
    intro x hx
    rw [hχ x (sphere_subset_closedBall hx)]
    exact hB ▸ ⟨N.symm ⟨x, sphere_subset_closedBall hx⟩, (hsphere _).mpr hx, rfl⟩
  have hcover : χ '' closedBall 0 1 = univ := by
    apply eq_univ_iff_forall.mpr
    intro y
    obtain ⟨u, hu⟩ := hSurj y
    let x := N u
    refine ⟨x.val, x.property, ?_⟩
    rw [hχ x.val x.property]
    change r (N.symm (N u)) = y
    rw [N.symm_apply_apply, hu]
  let _ : CWComplex B := b
  let _ : RelCWComplex.Finite B := hFin
  have hfinite (n : ℕ) : Finite (b.cell n) :=
    @RelCWComplex.FiniteType.finite_cell X _ B ∅
      (@CWComplex.instRelCWComplex X _ B b) hFin.toFiniteType n
  let c := SingleTwoCell.extendOneTwoCell B b hfinite hdim χ hc hb hs hcover
  refine ⟨χ, hc, hb, hs, hcover, (fun x => hχ x.val x.property), c,
    SingleTwoCell.extendOneTwoCell_finite _ _ _ _ _ _ _ _ _, ?_,
    SingleTwoCell.extendOneTwoCell_no_higher _ _ _ _ _ _ _ _ _,
    SingleTwoCell.extendOneTwoCell_lowEquiv _ _ _ _ _ _ _ _ _ 0 (by decide),
    SingleTwoCell.extendOneTwoCell_lowEquiv _ _ _ _ _ _ _ _ _ 1 (by decide),
    Sum.inr ⟨⟨rfl⟩⟩, ?_, ?_, ?_⟩
  · have _ : IsEmpty (b.cell 2) := hdim 2 le_rfl
    simpa using SingleTwoCell.extendOneTwoCell_card B b hfinite hdim χ hc hb hs hcover 2
  · intro i x
    exact SingleTwoCell.extendOneTwoCell_old_map _ _ _ _ _ _ _ _ _ 0 i x
  · intro i x
    exact SingleTwoCell.extendOneTwoCell_old_map _ _ _ _ _ _ _ _ _ 1 i x
  · exact SingleTwoCell.extendOneTwoCell_new_map _ _ _ _ _ _ _ _ _

end WP.Topology.FiniteActualArcs
