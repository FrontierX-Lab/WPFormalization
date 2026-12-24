import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Papers.WP.Proof.Geometry.FiniteNativeGraphCW
import Mathlib.Topology.Order.ProjIcc

/-! Exact open gaps between a finite saturated set of endpoints in a closed
interval. These are the actual prospective closed-interval graph cells. -/

noncomputable section
set_option autoImplicit false
open Set

namespace WP.V5.Stage1.CoherentLift

/-- An interval with consecutive actual endpoints of the finite subdivision. -/
def intervalGap (T : Finset ℝ) :=
  {ab : T × T // ab.1.val < ab.2.val ∧ ∀ x ∈ T, x ∉ Ioo ab.1.val ab.2.val}

instance (T : Finset ℝ) : Fintype (intervalGap T) := by
  unfold intervalGap
  exact Fintype.ofFinite _

def intervalGapLeft {T : Finset ℝ} (g : intervalGap T) : ℝ := g.val.1.val
def intervalGapRight {T : Finset ℝ} (g : intervalGap T) : ℝ := g.val.2.val

/-- Every original interval point away from the actual finite subdivision
lies in exactly one of its open gaps. -/
theorem exists_unique_intervalGap (T : Finset ℝ) {a b x : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hx : x ∈ Icc a b) (hne : x ∉ T) :
    ∃! g : intervalGap T, x ∈ Ioo (intervalGapLeft g) (intervalGapRight g) := by
  classical
  let L := T.filter (· ≤ x)
  let R := T.filter (x ≤ ·)
  have hL : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hx.1⟩⟩
  have hR : R.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hx.2⟩⟩
  let l := L.max' hL
  let r := R.min' hR
  have hl := Finset.mem_filter.mp (Finset.max'_mem L hL)
  have hr := Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hlx : l < x := lt_of_le_of_ne hl.2 fun he => hne (he ▸ hl.1)
  have hxr : x < r := lt_of_le_of_ne hr.2 fun he => hne (he.symm ▸ hr.1)
  have hNo (y : ℝ) (hy : y ∈ T) (h : y ∈ Ioo l r) : False := by
    by_cases hLower : y ≤ x
    · exact (not_le_of_gt h.1) (Finset.le_max' L y (Finset.mem_filter.mpr ⟨hy, hLower⟩))
    · have hUpper : x ≤ y := (lt_of_not_ge hLower).le
      exact (not_le_of_gt h.2) (Finset.min'_le R y (Finset.mem_filter.mpr ⟨hy, hUpper⟩))
  let g : intervalGap T := ⟨(⟨l, hl.1⟩, ⟨r, hr.1⟩), hlx.trans hxr, hNo⟩
  refine ⟨g, ⟨hlx, hxr⟩, ?_⟩
  intro g' hxg'
  have hl' : intervalGapLeft g' ≤ l :=
    Finset.le_max' L _ (Finset.mem_filter.mpr ⟨g'.val.1.property, hxg'.1.le⟩)
  have hr' : r ≤ intervalGapRight g' :=
    Finset.min'_le R _ (Finset.mem_filter.mpr ⟨g'.val.2.property, hxg'.2.le⟩)
  have heL : intervalGapLeft g' = l := le_antisymm hl' (by
    by_contra! h
    exact g'.property.2 l hl.1 ⟨h, hlx.trans hxg'.2⟩)
  have heR : intervalGapRight g' = r := le_antisymm (by
    by_contra! h
    exact g'.property.2 r hr.1 ⟨hxg'.1.trans hxr, h⟩) hr'
  exact Subtype.ext (Prod.ext (Subtype.ext heL) (Subtype.ext heR))

/-- A closed contact interval with endpoints in the actual subdivision
contains the full closed gap if it meets the original open gap. -/
theorem intervalGap_closed_subset_of_contact {T : Finset ℝ} (g : intervalGap T)
    {a b x : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hx : x ∈ Icc a b)
    (hg : x ∈ Ioo (intervalGapLeft g) (intervalGapRight g)) :
    Icc (intervalGapLeft g) (intervalGapRight g) ⊆ Icc a b := by
  have hl : a ≤ intervalGapLeft g := by
    by_contra! h
    exact g.property.2 a ha ⟨h, hx.1.trans_lt hg.2⟩
  have hr : intervalGapRight g ≤ b := by
    by_contra! h
    exact g.property.2 b hb ⟨hg.1.trans_le hx.2, h⟩
  exact Icc_subset_Icc hl hr

#print axioms exists_unique_intervalGap
#print axioms intervalGap_closed_subset_of_contact

end WP.V5.Stage1.CoherentLift

/-! A continuous injective paired-interval map with saturated endpoints
sends one actual open gap to another full original gap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped unitInterval

namespace WP.V5.Stage1.CoherentLift

/-- The literal interval image is a closed gap if both endpoint images are
in the finite subdivision and no interior image meets that subdivision. -/
theorem exists_intervalGap_eq_range_of_injective_interval (T : Finset ℝ) (F : C(I, ℝ))
    (hInj : Function.Injective F) (h₀ : F 0 ∈ T) (h₁ : F 1 ∈ T)
    (hInterior : ∀ t ∈ Ioo (0 : I) 1, F t ∉ T) :
    ∃ g : intervalGap T, range F = Icc (intervalGapLeft g) (intervalGapRight g) := by
  let a := min (F 0) (F 1)
  let b := max (F 0) (F 1)
  have hNe : F 0 ≠ F 1 := hInj.ne (by norm_num)
  have hab : a < b := min_lt_max.mpr hNe
  have ha : a ∈ T := by
    dsimp only [a]
    rcases le_total (F 0) (F 1) with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hb : b ∈ T := by
    dsimp only [b]
    rcases le_total (F 0) (F 1) with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hM : StrictMono F ∨ StrictAnti F := F.continuous.strictMono_of_inj_boundedOrder' hInj
  have hBound : range F ⊆ Icc a b := by
    rintro _ ⟨t,rfl⟩
    rcases hM with h | h
    · exact ⟨(min_le_left _ _).trans (h.monotone t.property.1),
        (h.monotone t.property.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (h.antitone t.property.2),
        (h.antitone t.property.1).trans (le_max_left _ _)⟩
  have hRange₀ : a ∈ range F := by
    dsimp only [a]
    rcases le_total (F 0) (F 1) with h | h
    · rw [min_eq_left h]; exact mem_range_self 0
    · rw [min_eq_right h]; exact mem_range_self 1
  have hRange₁ : b ∈ range F := by
    dsimp only [b]
    rcases le_total (F 0) (F 1) with h | h
    · rw [max_eq_right h]; exact mem_range_self 1
    · rw [max_eq_left h]; exact mem_range_self 0
  have hRange : range F = Icc a b := Subset.antisymm hBound
    ((isPreconnected_range F.continuous).ordConnected.out hRange₀ hRange₁)
  have hNo (x : ℝ) (hx : x ∈ T) (hx' : x ∈ Ioo a b) : False := by
    have hX : x ∈ range F := by rw [hRange]; exact Ioo_subset_Icc_self hx'
    obtain ⟨t, rfl⟩ := hX
    apply hInterior t ?_ hx
    refine ⟨lt_of_le_of_ne t.property.1 ?_, lt_of_le_of_ne t.property.2 ?_⟩
    · intro ht
      subst t
      rcases le_total (F 0) (F 1) with h | h
      · exact hx'.1.ne (min_eq_left h)
      · exact hx'.2.ne (max_eq_left h).symm
    · intro ht
      subst t
      rcases le_total (F 0) (F 1) with h | h
      · exact hx'.2.ne (max_eq_right h).symm
      · exact hx'.1.ne (min_eq_right h)
  exact ⟨⟨(⟨a,ha⟩,⟨b,hb⟩), hab, hNo⟩, hRange⟩

#print axioms exists_intervalGap_eq_range_of_injective_interval

end WP.V5.Stage1.CoherentLift

/-! A compact interval's actual quotient is a finite graph when a finite
saturated subdivision has injective open gaps and complete gap identifications. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.Topology.FiniteNativeGraph

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
variable {a b : ℝ} (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Icc a b)

/-- The original affine parameter on a genuine gap of the finite subdivision. -/
def intervalGapParameter (g : intervalGap T) (t : I) : Icc a b :=
  ⟨(1 - (t : ℝ))*intervalGapLeft g + (t : ℝ)*intervalGapRight g, by
    have hL : intervalGapLeft g ∈ Icc a b := hT _ g.val.1.property
    have hR : intervalGapRight g ∈ Icc a b := hT _ g.val.2.property
    have ht₀ : 0 ≤ (t : ℝ) := t.property.1
    have ht₁ : 0 ≤ 1-(t : ℝ) := sub_nonneg.mpr t.property.2
    constructor
    · calc
        a = (1-(t:ℝ))*a+(t:ℝ)*a := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hL.1 ht₁) (mul_le_mul_of_nonneg_left hR.1 ht₀)
    · calc
        _ ≤ (1-(t:ℝ))*b+(t:ℝ)*b :=
          add_le_add (mul_le_mul_of_nonneg_left hL.2 ht₁) (mul_le_mul_of_nonneg_left hR.2 ht₀)
        _ = b := by ring⟩

theorem continuous_intervalGapParameter (g : intervalGap T) : Continuous (intervalGapParameter T hT g) := by
  have ht : Continuous (fun t : I => (t : ℝ)) := continuous_subtype_val
  exact (((continuous_const.sub ht).mul_const (intervalGapLeft g)).add
    (ht.mul_const (intervalGapRight g))).subtype_mk _

theorem intervalGapParameter_mem_open (g : intervalGap T) (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    (intervalGapParameter T hT g t).val ∈ Ioo (intervalGapLeft g) (intervalGapRight g) := by
  have hGap : intervalGapLeft g < intervalGapRight g := g.property.1
  have ht₀ : 0 < (t : ℝ) := ht.1
  have ht₁ : (t : ℝ) < 1 := ht.2
  change intervalGapLeft g < (1 - (t : ℝ))*intervalGapLeft g + (t : ℝ)*intervalGapRight g ∧
    (1 - (t : ℝ))*intervalGapLeft g + (t : ℝ)*intervalGapRight g < intervalGapRight g
  constructor
  · nlinarith only [mul_pos ht₀ (sub_pos.mpr hGap)]
  · nlinarith only [mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hGap)]

theorem intervalGapParameter_mem_closed (g : intervalGap T) (t : I) :
    (intervalGapParameter T hT g t).val ∈ Icc (intervalGapLeft g) (intervalGapRight g) := by
  have h : intervalGapLeft g ≤ intervalGapRight g := g.property.1.le
  have ht₀ : 0 ≤ (t : ℝ) := t.property.1
  have ht₁ : 0 ≤ 1-(t : ℝ) := sub_nonneg.mpr t.property.2
  change (1-(t:ℝ))*intervalGapLeft g+(t:ℝ)*intervalGapRight g ∈ _
  constructor
  · calc
      intervalGapLeft g = (1-(t:ℝ))*intervalGapLeft g+(t:ℝ)*intervalGapLeft g := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left h ht₀)
  · calc
      _ ≤ (1-(t:ℝ))*intervalGapRight g+(t:ℝ)*intervalGapRight g :=
        add_le_add (mul_le_mul_of_nonneg_left h ht₁) le_rfl
      _ = intervalGapRight g := by ring

theorem intervalGapParameter_injective (g : intervalGap T) :
    Function.Injective (intervalGapParameter T hT g) := by
  intro s t he
  have hp := congrArg Subtype.val he
  change (1-(s:ℝ))*intervalGapLeft g+(s:ℝ)*intervalGapRight g =
    (1-(t:ℝ))*intervalGapLeft g+(t:ℝ)*intervalGapRight g at hp
  have h : ((s:ℝ)-(t:ℝ))*(intervalGapRight g-intervalGapLeft g) = 0 := by linear_combination hp
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr g.property.1.ne')))

theorem intervalGapParameter_zero (g : intervalGap T) :
    (intervalGapParameter T hT g 0).val = intervalGapLeft g := by
  simp [intervalGapParameter]

theorem intervalGapParameter_one (g : intervalGap T) :
    (intervalGapParameter T hT g 1).val = intervalGapRight g := by
  simp [intervalGapParameter]

theorem intervalGapParameter_surj_gap (g : intervalGap T) (x : Icc a b)
    (hx : x.val ∈ Icc (intervalGapLeft g) (intervalGapRight g)) :
    x ∈ range (intervalGapParameter T hT g) := by
  have hd : 0 < intervalGapRight g - intervalGapLeft g := sub_pos.mpr g.property.1
  let t : I := ⟨(x.val - intervalGapLeft g)/(intervalGapRight g - intervalGapLeft g),
    div_nonneg (sub_nonneg.mpr hx.1) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right hx.2 _)⟩
  refine ⟨t, Subtype.ext ?_⟩
  change (1 - (t : ℝ))*intervalGapLeft g + (t : ℝ)*intervalGapRight g = x.val
  dsimp only [t]
  field_simp [hd.ne'] <;> ring

/-- Realize the actual interval quotient as the true finite CW of the
original projected gap arcs. Its ambient carrier is exactly the actual
image of the given continuous quotient map. -/
theorem exists_finiteGraphCW_on_interval_quotient
    (q : C(Icc a b, Y)) (ha : a ∈ T) (hb : b ∈ T)
    (hSat : ∀ x y : Icc a b, q x = q y → x.val ∈ T → y.val ∈ T)
    (hInj : ∀ (g : intervalGap T),
      InjOn (fun t => q (intervalGapParameter T hT g t)) (Ioo (0 : I) 1))
    (hPair : ∀ (g h : intervalGap T) (s t : I),
      s ∈ Ioo (0 : I) 1 → t ∈ Ioo (0 : I) 1 →
      q (intervalGapParameter T hT g s) = q (intervalGapParameter T hT h t) →
      range (fun u => q (intervalGapParameter T hT g u)) = range (fun u => q (intervalGapParameter T hT h u))) :
    ∃ C : CWComplex (univ : Set (range q)),
      letI := C
      CWComplex.Finite (univ : Set (range q)) ∧ ∀ n, 2 ≤ n → IsEmpty (C.cell n) := by
  classical
  let vmap (x : T) := q ⟨x.val, hT x.val x.property⟩
  let V := range vmap
  let gmap (g : intervalGap T) (t : I) := q (intervalGapParameter T hT g t)
  let J := range (fun g : intervalGap T => range (gmap g))
  letI : Fintype V := (finite_range vmap).fintype
  letI : Fintype J := (finite_range (fun g : intervalGap T => range (gmap g))).fintype
  let g (j : J) := j.property.choose
  have hg (j : J) : range (gmap (g j)) = j.val := j.property.choose_spec
  let arc (j : J) := gmap (g j)
  have hArc (j : J) : Continuous (arc j) := q.continuous.comp (continuous_intervalGapParameter T hT _)
  have hEnd (j : J) : arc j 0 ∈ range ((↑) : V → Y) ∧ arc j 1 ∈ range ((↑) : V → Y) := by
    constructor
    · refine ⟨⟨vmap (g j).val.1, mem_range_self _⟩, ?_⟩
      apply congrArg q
      exact Subtype.ext (intervalGapParameter_zero T hT (g j)).symm
    · refine ⟨⟨vmap (g j).val.2, mem_range_self _⟩, ?_⟩
      apply congrArg q
      exact Subtype.ext (intervalGapParameter_one T hT (g j)).symm
  have hAvoid (j : J) (t : I) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) : arc j t ∉ range ((↑) : V → Y) := by
    rintro ⟨⟨y, ⟨x, rfl⟩⟩, he⟩
    have h := hSat ⟨x.val,hT _ x.property⟩ (intervalGapParameter T hT (g j) t) he x.property
    exact (g j).property.2 _ h (intervalGapParameter_mem_open T hT (g j) t ⟨ht₀,ht₁⟩)
  have hFibre (i j : J) (s t : I) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1)
      (he : arc i s = arc j t) : i = j ∧ s = t := by
    have hs : s ∈ Ioo (0 : I) 1 := by
      refine ⟨lt_of_le_of_ne (by exact s.property.1) ?_,lt_of_le_of_ne (by exact s.property.2) ?_⟩
      · intro hz; subst s; exact hAvoid j t ht₀ ht₁ (he ▸ (hEnd i).1)
      · intro hz; subst s; exact hAvoid j t ht₀ ht₁ (he ▸ (hEnd i).2)
    have hij : i = j := Subtype.ext ((hg i).symm.trans ((hPair (g i) (g j) s t hs ⟨ht₀,ht₁⟩ he).trans (hg j)))
    subst i
    exact ⟨rfl, hInj (g j) hs ⟨ht₀,ht₁⟩ he⟩
  have hCover : range ((↑) : V → Y) ∪ (⋃ j : J, range (arc j)) = range q := by
    apply Set.Subset.antisymm
    · rintro y (⟨x,rfl⟩ | hy)
      · obtain ⟨u,hu⟩ := x.property
        exact ⟨⟨u.val,hT _ u.property⟩,hu⟩
      · obtain ⟨j,t,rfl⟩ := mem_iUnion.mp hy
        exact mem_range_self (intervalGapParameter T hT (g j) t)
    · rintro y ⟨x,rfl⟩
      by_cases hx : x.val ∈ T
      · exact Or.inl ⟨⟨vmap ⟨x.val,hx⟩,mem_range_self _⟩,rfl⟩
      · obtain ⟨i,hi,_⟩ := exists_unique_intervalGap T ha hb x.property hx
        let j : J := ⟨range (gmap i), mem_range_self i⟩
        obtain ⟨t,rfl⟩ := intervalGapParameter_surj_gap T hT i x ⟨hi.1.le,hi.2.le⟩
        refine Or.inr (mem_iUnion.mpr ⟨j,?_⟩)
        change gmap i t ∈ range (gmap (g j))
        rw [hg j]
        exact mem_range_self t
  let D := range q
  let vertices (v : V) : D := ⟨v.val, by
    obtain ⟨x, hx⟩ := v.property
    exact ⟨⟨x.val,hT _ x.property⟩,hx⟩⟩
  let arcs (j : J) (t : I) : D := ⟨arc j t, mem_range_self _⟩
  have hv : Function.Injective vertices := fun _ _ h => Subtype.ext (congrArg (fun x : D => x.val) h)
  have hA (j : J) : Continuous (arcs j) := (hArc j).subtype_mk _
  have hends (j : J) : arcs j 0 ∈ range vertices ∧ arcs j 1 ∈ range vertices := by
    obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := hEnd j
    exact ⟨⟨v,Subtype.ext hv⟩,⟨w,Subtype.ext hw⟩⟩
  have hfib (i j : J) (s t : I) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1)
      (he : arcs i s = arcs j t) : i = j ∧ s = t := hFibre i j s t ht₀ ht₁ (congrArg Subtype.val he)
  have hno (i : J) (t : I) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) : arcs i t ∉ range vertices := by
    rintro ⟨v,hv⟩
    exact hAvoid i t ht₀ ht₁ ⟨v,congrArg Subtype.val hv⟩
  have hcover : range vertices ∪ (⋃ j : J, range (arcs j)) = univ := by
    apply Set.eq_univ_of_forall
    intro y
    have hy : y.val ∈ range ((↑) : V → Y) ∪ ⋃ j : J, range (arc j) := by rw [hCover]; exact y.property
    rcases hy with ⟨v,hv⟩| hy
    · exact Or.inl ⟨v,Subtype.ext hv⟩
    · obtain ⟨j,t,ht⟩ := mem_iUnion.mp hy
      exact Or.inr (mem_iUnion.mpr ⟨j,t,Subtype.ext ht⟩)
  let C := finiteNativeGraphCW (univ : Set D) vertices arcs hv hA hends hfib hno hcover
  refine ⟨C, finiteNativeGraphCW_finite _ _ _ hv hA hends hfib hno hcover, fun n hn => ?_⟩
  change IsEmpty (graphCell V J n)
  obtain ⟨k,hk⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  rw [hk]
  change IsEmpty PEmpty
  infer_instance

#print axioms exists_finiteGraphCW_on_interval_quotient

end WP.V5.Stage1.CoherentLift

/-! Finite subdividing endpoints for an original interval with compact
connected contacts and the given fixed-point-free pairing maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped unitInterval

namespace WP.V5.Stage1.CoherentLift

variable {Y J : Type} [TopologicalSpace Y] [T2Space Y] [Finite J]

/-- The finite graph is formed on the same image of the original orbit
projection and uses complete arcs induced by the given contact maps. -/
theorem exists_finiteGraphCW_of_interval_contacts {a b : ℝ} (hab : a ≤ b)
    (q : C(Icc a b, Y)) (A : J → Set (Icc a b)) (P : ∀ j, C(A j, Icc a b))
    (hCompact : ∀ j, IsCompact (A j)) (hConn : ∀ j, IsPreconnected (A j))
    (hFinite : ∀ x : Icc a b, (q ⁻¹' {q x}).Finite)
    (hInjective : ∀ j, Function.Injective (P j))
    (hFixed : ∀ (j : J) (x : A j), P j x ≠ x.val)
    (hProj : ∀ (j : J) (x : A j), q (P j x) = q x.val)
    (hPair : ∀ x y : Icc a b, q x = q y → x ≠ y → ∃ (j : J) (hx : x ∈ A j), P j ⟨x,hx⟩ = y) :
    ∃ C : CWComplex (univ : Set (range q)),
      letI := C
      CWComplex.Finite (univ : Set (range q)) ∧ ∀ n, 2 ≤ n → IsEmpty (C.cell n) := by
  classical
  let a₀ : Icc a b := ⟨a, le_rfl, hab⟩
  let b₀ : Icc a b := ⟨b, hab, le_rfl⟩
  let J₀ := {j : J // (A j).Nonempty}
  let B (j : J) := (Subtype.val : Icc a b → ℝ) '' A j
  have hBCompact (j : J) : IsCompact (B j) := (hCompact j).image continuous_subtype_val
  have hBConn (j : J) : IsPreconnected (B j) := (hConn j).image _ continuous_subtype_val.continuousOn
  have hlo (j : J₀) : sInf (B j.val) ∈ B j.val := (hBCompact j.val).sInf_mem (j.property.image _)
  have hhi (j : J₀) : sSup (B j.val) ∈ B j.val := (hBCompact j.val).sSup_mem (j.property.image _)
  let lo (j : J₀) : Icc a b := ⟨sInf (B j.val), by obtain ⟨x,_,h⟩ := hlo j; exact h ▸ x.property⟩
  let hi (j : J₀) : Icc a b := ⟨sSup (B j.val), by obtain ⟨x,_,h⟩ := hhi j; exact h ▸ x.property⟩
  have hB (j : J₀) : B j.val = Icc (lo j).val (hi j).val := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨csInf_le (hBCompact j.val).bddBelow hx, le_csSup (hBCompact j.val).bddAbove hx⟩
    · exact (hBConn j.val).ordConnected.out (hlo j) (hhi j)
  let V := ({a₀,b₀} : Set (Icc a b)) ∪ (range lo ∪ range hi)
  let S := ⋃ x ∈ V, q ⁻¹' {q x}
  have hV : V.Finite := ((finite_singleton b₀).insert a₀).union ((finite_range lo).union (finite_range hi))
  have hS : S.Finite := hV.biUnion (fun x _ => hFinite x)
  have hBase (x : Icc a b) (hx : x ∈ V) : x ∈ S := mem_iUnion₂.mpr ⟨x,hx,rfl⟩
  have hSatS (x y : Icc a b) (he : q x = q y) (hx : x ∈ S) : y ∈ S := by
    obtain ⟨z,hz,he'⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨z,hz,he.symm.trans he'⟩
  let T := (hS.image (Subtype.val : Icc a b → ℝ)).toFinset
  have hT (x : ℝ) (hx : x ∈ T) : x ∈ Icc a b := by
    have hx' : x ∈ (Subtype.val : Icc a b → ℝ) '' S := (hS.image (Subtype.val : Icc a b → ℝ)).mem_toFinset.mp hx
    obtain ⟨z,_,rfl⟩ := hx'
    exact z.property
  have hST (x : Icc a b) : x.val ∈ T ↔ x ∈ S := by
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨z,hz,h⟩
      rwa [← Subtype.ext h]
    · exact mem_image_of_mem _
  have ha : a ∈ T := (hST a₀).mpr (hBase a₀ (Or.inl (by simp)))
  have hb : b ∈ T := (hST b₀).mpr (hBase b₀ (Or.inl (by simp)))
  have hSat (x y : Icc a b) (he : q x = q y) (hx : x.val ∈ T) : y.val ∈ T :=
    (hST y).mpr (hSatS x y he ((hST x).mp hx))
  let cp := intervalGapParameter T hT
  have hWhole (g : intervalGap T) (x : Icc a b) (hx : x.val ∈ Ioo (intervalGapLeft g) (intervalGapRight g))
      (j : J) (hj : x ∈ A j) : ∀ y : Icc a b,
        y.val ∈ Icc (intervalGapLeft g) (intervalGapRight g) → y ∈ A j := by
    let j' : J₀ := ⟨j,x,hj⟩
    have hx' : x.val ∈ Icc (lo j').val (hi j').val := hB j' ▸ mem_image_of_mem _ hj
    have hl : (lo j').val ∈ T := (hST _).mpr (hBase _ (Or.inr (Or.inl (mem_range_self j'))))
    have hu : (hi j').val ∈ T := (hST _).mpr (hBase _ (Or.inr (Or.inr (mem_range_self j'))))
    intro y hy
    obtain ⟨z,hz,he⟩ := (hB j').symm ▸ intervalGap_closed_subset_of_contact g hl hu hx' hx hy
    exact Subtype.ext he ▸ hz
  have hMove (g : intervalGap T) (j : J) (hj : ∀ t : I, cp g t ∈ A j) :
      ∃ g' : intervalGap T, range (fun t => (P j ⟨cp g t,hj t⟩).val) =
        Icc (intervalGapLeft g') (intervalGapRight g') := by
    let F : C(I,ℝ) := ⟨fun t => (P j ⟨cp g t,hj t⟩).val,
      continuous_subtype_val.comp ((P j).continuous.comp ((continuous_intervalGapParameter T hT g).subtype_mk _))⟩
    have hFinj : Function.Injective F := Subtype.val_injective.comp ((hInjective j).comp (fun _ _ h => intervalGapParameter_injective T hT g (congrArg Subtype.val h)))
    have hF0 : F 0 ∈ T := hSat _ _ (hProj j ⟨cp g 0,hj 0⟩).symm
      (by rw [intervalGapParameter_zero]; exact g.val.1.property)
    have hF1 : F 1 ∈ T := hSat _ _ (hProj j ⟨cp g 1,hj 1⟩).symm
      (by rw [intervalGapParameter_one]; exact g.val.2.property)
    have hFin (t : I) (ht : t ∈ Ioo (0 : I) 1) : F t ∉ T := by
      intro h
      exact g.property.2 _ (hSat _ _ (hProj j ⟨cp g t,hj t⟩) h) (intervalGapParameter_mem_open T hT g t ht)
    exact exists_intervalGap_eq_range_of_injective_interval T F hFinj hF0 hF1 hFin
  have hSame (g : intervalGap T) (j : J) (hj : ∀ t : I, cp g t ∈ A j)
      (hIm : range (fun t => (P j ⟨cp g t,hj t⟩).val) = Icc (intervalGapLeft g) (intervalGapRight g)) : False := by
    have hm (x : Icc a b) (hx : x.val ∈ Icc (intervalGapLeft g) (intervalGapRight g)) : x ∈ A j := by
      obtain ⟨t,rfl⟩ := intervalGapParameter_surj_gap T hT g x hx
      exact hj t
    let l := intervalGapLeft g
    let u := intervalGapRight g
    let E (x : ℝ) : A j := by
      let z := projIcc l u g.property.1.le x
      let w : Icc a b := ⟨z.val, (hT _ g.val.1.property).1.trans z.property.1,
        z.property.2.trans (hT _ g.val.2.property).2⟩
      exact ⟨w, hm w z.property⟩
    have hE : Continuous E := ((continuous_subtype_val.comp continuous_projIcc).subtype_mk _).subtype_mk _
    let F (x : ℝ) := (P j (E x)).val
    have hF : Continuous F := continuous_subtype_val.comp ((P j).continuous.comp hE)
    have hMaps : MapsTo F (Icc l u) (Icc l u) := by
      intro x hx
      obtain ⟨t,ht⟩ := intervalGapParameter_surj_gap T hT g (E x).val (projIcc l u g.property.1.le x).property
      rw [← hIm]
      exact ⟨t, congrArg (fun z : A j => (P j z).val) (Subtype.ext ht)⟩
    obtain ⟨x,hx,hFix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hF.continuousOn g.property.1.le hMaps
    apply hFixed j (E x)
    apply Subtype.ext
    exact (show F x = x from hFix).trans (congrArg Subtype.val (projIcc_of_mem g.property.1.le hx)).symm
  have hGapEq (g g' : intervalGap T) (t : I) (ht : t ∈ Ioo (0 : I) 1)
      (hm : (cp g t).val ∈ Icc (intervalGapLeft g') (intervalGapRight g')) : g' = g := by
    have hin := intervalGapParameter_mem_open T hT g t ht
    have hNot : (cp g t).val ∉ T := fun h => g.property.2 _ h hin
    have hm' : (cp g t).val ∈ Ioo (intervalGapLeft g') (intervalGapRight g') :=
      ⟨lt_of_le_of_ne hm.1 (fun h => hNot (h ▸ g'.val.1.property)),
        lt_of_le_of_ne hm.2 (fun h => hNot (h.symm ▸ g'.val.2.property))⟩
    obtain ⟨v,_,hv⟩ := exists_unique_intervalGap T ha hb (cp g t).property hNot
    exact (hv g' hm').trans (hv g hin).symm
  have hCross (g g' : intervalGap T) (s t : I) (hs : s ∈ Ioo (0 : I) 1) (ht : t ∈ Ioo (0 : I) 1)
      (he : q (cp g s) = q (cp g' t)) (hn : cp g s ≠ cp g' t) :
      ∃ j : J, ∃ hJ : ∀ w : I, cp g w ∈ A j,
        range (fun w => (P j ⟨cp g w,hJ w⟩).val) = Icc (intervalGapLeft g') (intervalGapRight g') := by
    obtain ⟨j,hj,hY⟩ := hPair _ _ he hn
    have hJ (w : I) : cp g w ∈ A j := hWhole g _ (intervalGapParameter_mem_open T hT g s hs) j hj
      _ (intervalGapParameter_mem_closed T hT g w)
    obtain ⟨k,hk⟩ := hMove g j hJ
    have hMem : (cp g' t).val ∈ Icc (intervalGapLeft k) (intervalGapRight k) := by
      rw [← hk]
      exact ⟨s, congrArg Subtype.val hY⟩
    exact ⟨j,hJ,hGapEq g' k t ht hMem ▸ hk⟩
  refine exists_finiteGraphCW_on_interval_quotient T hT q ha hb hSat ?_ ?_
  · intro g s hs t ht he
    by_contra hn
    obtain ⟨j,hJ,hIm⟩ := hCross g g s t hs ht he (fun he => hn (intervalGapParameter_injective T hT g he))
    exact hSame g j hJ hIm
  · intro g g' s t hs ht he
    by_cases hn : cp g s = cp g' t
    · have hMem : (cp g' t).val ∈ Icc (intervalGapLeft g) (intervalGapRight g) :=
        hn ▸ intervalGapParameter_mem_closed T hT g s
      have hEq := hGapEq g' g t ht hMem
      subst g'
      rfl
    obtain ⟨j,hJ,hIm⟩ := hCross g g' s t hs ht he hn
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩
      let y := P j ⟨cp g u,hJ u⟩
      have hy : y.val ∈ Icc (intervalGapLeft g') (intervalGapRight g') := hIm ▸ mem_range_self u
      obtain ⟨v,hv⟩ := intervalGapParameter_surj_gap T hT g' y hy
      exact ⟨v, (congrArg q hv).trans (hProj j _)⟩
    · rintro _ ⟨v,rfl⟩
      obtain ⟨u,hu⟩ := hIm.symm ▸ intervalGapParameter_mem_closed T hT g' v
      exact ⟨u,(hProj j ⟨cp g u,hJ u⟩).symm.trans (congrArg q (Subtype.ext hu))⟩

#print axioms exists_finiteGraphCW_of_interval_contacts

end WP.V5.Stage1.CoherentLift
