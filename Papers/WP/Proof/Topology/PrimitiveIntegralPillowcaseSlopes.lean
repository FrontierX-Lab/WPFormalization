import Papers.WP.Proof.Topology.PrimitiveIntegralPuncturedTorusSlopes

/-! On the unbranched part of the two-fold torus quotient, the images of
adjacent primitive slope circles have exactly two intersections. -/

noncomputable section
set_option autoImplicit false

open Set Function

namespace WP.Topology

abbrev RegularSlopeTorus := {p : IntegralSlopeTorus // p ≠ -p}

/-- The two actual points over an unbranched image are the opposite points
of the original torus. -/
def regularSlopeTorusOpposite : Setoid RegularSlopeTorus where
  r p q := p.val = q.val ∨ p.val = -q.val
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro p q h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h,neg_neg])
    trans := by
      intro p q r h k
      rcases h with h | h <;> rcases k with k | k
      · exact Or.inl (h.trans k)
      · exact Or.inr (h.trans k)
      · exact Or.inr (h.trans (congrArg Neg.neg k))
      · exact Or.inl (by rw [h,k,neg_neg]) }

abbrev RegularSlopePillowcase := Quotient regularSlopeTorusOpposite

private theorem neg_circle_range (u : PrimitiveIntegralSlope) (p : IntegralSlopeTorus) :
    range (u.torusCircle (-p)) = Neg.neg '' range (u.torusCircle p) := by
  have h (s : UnitAddCircle) : u.torusCircle (-p) (-s) = -u.torusCircle p s := by
    simp only [PrimitiveIntegralSlope.torusCircle,smul_neg,neg_add_rev]
    rw [add_comm]
    rfl
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨u.torusCircle p (-s),mem_range_self _,?_⟩
    rw [← h,neg_neg]
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨-s,h s⟩

/-- Every primitive slope has an embedded circle on the unbranched
pillowcase. Two adjacent slopes give exactly two distinct projected
intersections, keeping the precise quotient by inversion. -/
theorem exists_regular_pillowcase_slope_circle_system :
    ∃ f : PrimitiveIntegralSlope → UnitAddCircle → RegularSlopePillowcase,
      (∀ u, Continuous (f u) ∧ Injective (f u)) ∧
      ∀ u v, u.Adjacent v → ∃ p q, p ≠ q ∧ range (f u) ∩ range (f v) = {p,q} := by
  choose p hp using fun u : PrimitiveIntegralSlope => u.exists_torusCircle_disjoint_negative
  have hRegular (u : PrimitiveIntegralSlope) (s : UnitAddCircle) :
      u.torusCircle (p u) s ≠ -u.torusCircle (p u) s := by
    intro he
    exact disjoint_left.mp (hp u) (mem_range_self s)
      ⟨u.torusCircle (p u) s, mem_range_self s, he.symm⟩
  let g (u : PrimitiveIntegralSlope) (s : UnitAddCircle) : RegularSlopeTorus :=
    ⟨u.torusCircle (p u) s, hRegular u s⟩
  let Q : RegularSlopeTorus → RegularSlopePillowcase := Quotient.mk _
  let f (u : PrimitiveIntegralSlope) := Q ∘ g u
  have hOpp (u v : PrimitiveIntegralSlope) (s t : UnitAddCircle) :
      f u s = f v t ↔ u.torusCircle (p u) s = v.torusCircle (p v) t ∨
        u.torusCircle (p u) s = -v.torusCircle (p v) t :=
    ⟨fun h => @Quotient.exact _ regularSlopeTorusOpposite _ _ h,
      fun h => @Quotient.sound _ regularSlopeTorusOpposite _ _ h⟩
  have hInj (u : PrimitiveIntegralSlope) : Injective (f u) := by
    intro a b h
    rcases (hOpp u u a b).mp h with h | h
    · exact (u.torusCircle_injective _) h
    · exact (disjoint_left.mp (hp u) (mem_range_self a)
        ⟨u.torusCircle (p u) b, mem_range_self b, h.symm⟩).elim
  refine ⟨f,fun u => ⟨continuous_quotient_mk'.comp
    ((u.torusCircle_continuous _).subtype_mk _),hInj u⟩,?_⟩
  intro u v huv
  obtain ⟨x,hx⟩ := PrimitiveIntegralSlope.torusCircle_adjacent_intersection huv (p u) (p v)
  obtain ⟨y,hy⟩ := PrimitiveIntegralSlope.torusCircle_adjacent_intersection huv (p u) (-p v)
  rw [neg_circle_range] at hy
  have hx₀ : x ∈ range (u.torusCircle (p u)) ∩ range (v.torusCircle (p v)) := by
    rw [hx]
    exact mem_singleton x
  have hy₀ : y ∈ range (u.torusCircle (p u)) ∩ Neg.neg '' range (v.torusCircle (p v)) := by
    rw [hy]
    exact mem_singleton y
  obtain ⟨sx,hsx⟩ := hx₀.1
  obtain ⟨sy,hsy⟩ := hy₀.1
  obtain ⟨tx,htx⟩ := hx₀.2
  obtain ⟨_,⟨ty,rfl⟩,hty⟩ := hy₀.2
  have hQx : f u sx = f v tx := (hOpp u v sx tx).mpr (Or.inl (hsx.trans htx.symm))
  have hQy : f u sy = f v ty := (hOpp u v sy ty).mpr (Or.inr (hsy.trans hty.symm))
  have hNe : f u sx ≠ f u sy := by
    intro he
    have hEq := hInj u he
    have hxy : x = y := hsx.symm.trans ((congrArg (u.torusCircle (p u)) hEq).trans hsy)
    exact disjoint_left.mp (hp v) hx₀.2 (hxy.symm ▸ hy₀.2)
  refine ⟨f u sx,f u sy,hNe,?_⟩
  ext z
  constructor
  · rintro ⟨⟨a,rfl⟩,b,hb⟩
    rcases (hOpp u v a b).mp hb.symm with he | he
    · have hp₀ : u.torusCircle (p u) a = x := mem_singleton_iff.mp
        (hx ▸ (show u.torusCircle (p u) a ∈
          range (u.torusCircle (p u)) ∩ range (v.torusCircle (p v)) from
            ⟨mem_range_self _,b,he.symm⟩))
      exact mem_insert_iff.mpr (Or.inl
        (congrArg (f u) ((u.torusCircle_injective _) (hp₀.trans hsx.symm))))
    · have hp₁ : u.torusCircle (p u) a = y := mem_singleton_iff.mp
        (hy ▸ (show u.torusCircle (p u) a ∈
          range (u.torusCircle (p u)) ∩ Neg.neg '' range (v.torusCircle (p v)) from
            ⟨mem_range_self _,v.torusCircle (p v) b,mem_range_self _,he.symm⟩))
      exact mem_insert_of_mem _ (mem_singleton_iff.mpr
        (congrArg (f u) ((u.torusCircle_injective _) (hp₁.trans hsy.symm))))
  · intro hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact ⟨mem_range_self _,tx,hQx.symm⟩
    · obtain rfl := mem_singleton_iff.mp hz
      exact ⟨mem_range_self _,ty,hQy.symm⟩

end WP.Topology
