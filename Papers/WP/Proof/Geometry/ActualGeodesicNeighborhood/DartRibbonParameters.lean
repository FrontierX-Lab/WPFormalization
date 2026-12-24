import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.DartRibbonGluing

/-! The actual boundary walk uses the literal parameters of the original
embedded graph. At a vertex its fibers are endpoints, and at an interior
point only the two oriented darts of that edge occur. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped unitInterval
universe u v

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration

/-- Travel along the original unoriented edge in its written orientation. -/
def originalDartForwardCoordinate (backward : Bool) : I ≃ₜ I :=
  if backward then unitInterval.symmHomeomorph else Homeomorph.refl I

/-- The unit interval normalized to the actual positive arclength. -/
def unitIntervalArclength (L : ℝ) (hL : 0 < L) : I ≃ₜ Icc (0 : ℝ) L where
  toFun t := ⟨L*t.val,mul_nonneg hL.le t.property.1,
    (mul_le_mul_of_nonneg_left t.property.2 hL.le).trans_eq (mul_one _)⟩
  invFun t := ⟨t.val/L,div_nonneg t.property.1 hL.le,(div_le_one hL).mpr t.property.2⟩
  left_inv t := Subtype.ext (mul_div_cancel_left₀ t.val hL.ne')
  right_inv t := Subtype.ext (by change L*(t.val/L) = t.val; rw [mul_comm,div_mul_cancel₀ _ hL.ne'])
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.div_const _).subtype_mk _

variable {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u, v} X)

theorem originalDartForwardCoordinate_parameter (d : NetworkDart N) (t : I) :
    dartParameter N d t = N.start d.1 + (N.finish d.1-N.start d.1) *
      (originalDartForwardCoordinate d.2 t).val := by
  obtain ⟨e,b⟩ := d
  cases b
  · change (1-t.val)*N.start e+t.val*N.finish e = N.start e + (N.finish e-N.start e)*t.val
    ring
  · change (1-t.val)*N.finish e+t.val*N.start e =
       N.start e + (N.finish e-N.start e)*(1-t.val)
    ring

theorem dartParameter_mem_interval (d : NetworkDart N) (t : I) :
    dartParameter N d t ∈ Icc (N.start d.1) (N.finish d.1) := by
  let s := originalDartForwardCoordinate d.2 t
  have hL := sub_pos.mpr (N.interval_pos d.1)
  rw [originalDartForwardCoordinate_parameter]
  change _ ≤ _ + _ * s.val ∧ _ + _ * s.val ≤ _
  have ha := mul_nonneg hL.le s.property.1
  have hb := mul_le_mul_of_nonneg_left s.property.2 hL.le
  constructor <;> linarith only [ha,hb]

theorem dartParameter_mem_open_interval (d : NetworkDart N) (t : I)
    (ht₀ : 0 < t.val) (ht₁ : t.val < 1) :
    dartParameter N d t ∈ Ioo (N.start d.1) (N.finish d.1) := by
  let s := originalDartForwardCoordinate d.2 t
  have hL := sub_pos.mpr (N.interval_pos d.1)
  have hs : 0 < s.val ∧ s.val < 1 := by
    obtain ⟨e,b⟩ := d
    cases b
    · exact ⟨ht₀,ht₁⟩
    · change 0 < 1-t.val ∧ 1-t.val < 1
      constructor <;> linarith only [ht₀,ht₁]
  rw [originalDartForwardCoordinate_parameter]
  change _ < _ + _ * s.val ∧ _ + _ * s.val < _
  have ha := mul_pos hL hs.1
  have hb := mul_lt_mul_of_pos_left hs.2 hL
  constructor <;> linarith only [ha,hb]

/-- Literal graph points at vertices have only endpoint representatives. -/
theorem dartPoint_at_vertex (p : NetworkDart N × I) (hx : dartPoint N p ∈ N.vertices) :
    (p.2 = 0 ∧ dartPoint N p = dartStart N p.1) ∨
      (p.2 = 1 ∧ dartPoint N p = dartFinish N p.1) := by
  have ht₀ := p.2.property.1
  have ht₁ := p.2.property.2
  rcases eq_or_lt_of_le ht₀ with h₀ | h₀
  · have h : p.2 = 0 := Subtype.ext h₀.symm
    refine Or.inl ⟨h,?_⟩
    change dartPoint N (p.1,p.2) = _
    rw [h,dartPoint_zero]
  · rcases eq_or_lt_of_le ht₁ with h₁ | h₁
    · have h : p.2 = 1 := Subtype.ext h₁
      refine Or.inr ⟨h,?_⟩
      change dartPoint N (p.1,p.2) = _
      rw [h,dartPoint_one]
    · exact (disjoint_left.mp (N.interior_avoids p.1.1)
        ⟨dartParameter N p.1 p.2,dartParameter_mem_open_interval N p.1 p.2 h₀ h₁,rfl⟩ hx).elim

/-- A literal point in the interior of its original edge can only have
the two orientations of that one edge as representatives. -/
theorem dartPoint_at_edge_interior (p : NetworkDart N × I) (e : N.Edge) (t : ℝ)
    (ht : t ∈ Ioo (N.start e) (N.finish e)) (he : dartPoint N p = N.curve e t) :
    p.1.1 = e ∧ dartParameter N p.1 p.2 = t ∧ 0 < p.2.val ∧ p.2.val < 1 := by
  have hAway : dartPoint N p ∉ N.vertices := fun h => disjoint_left.mp
    (N.interior_avoids e) ⟨t,ht,he.symm⟩ h
  have hZero : p.2 ≠ 0 := by
    intro hz
    apply hAway
    have he' : dartPoint N p = dartStart N p.1 := by
      change dartPoint N (p.1,p.2) = _
      rw [hz,dartPoint_zero]
    rw [he']
    obtain ⟨d,dir⟩ := p.1
    cases dir
    · exact N.start_vertex d
    · exact N.finish_vertex d
  have hOne : p.2 ≠ 1 := by
    intro hz
    apply hAway
    have he' : dartPoint N p = dartFinish N p.1 := by
      change dartPoint N (p.1,p.2) = _
      rw [hz,dartPoint_one]
    rw [he']
    obtain ⟨d,dir⟩ := p.1
    cases dir
    · exact N.finish_vertex d
    · exact N.start_vertex d
  have hp₀ : 0 < p.2.val := lt_of_le_of_ne p.2.property.1 fun h => hZero (Subtype.ext h.symm)
  have hp₁ : p.2.val < 1 := lt_of_le_of_ne p.2.property.2 fun h => hOne (Subtype.ext h)
  have hPar := dartParameter_mem_open_interval N p.1 p.2 hp₀ hp₁
  have hSame : p.1.1 = e := by
    by_contra h
    exact disjoint_left.mp (N.interiors_disjoint p.1.1 e h)
      ⟨dartParameter N p.1 p.2,hPar,rfl⟩ ⟨t,ht,he.symm⟩
  refine ⟨hSame,?_,hp₀,hp₁⟩
  have ht' : t ∈ Ico (N.start p.1.1) (N.finish p.1.1) := hSame.symm ▸ ⟨ht.1.le,ht.2⟩
  have he' : N.curve p.1.1 (dartParameter N p.1 p.2) = N.curve p.1.1 t :=
    he.trans (congrArg (fun e => N.curve e t) hSame.symm)
  exact N.interval_injective p.1.1 ⟨hPar.1.le,hPar.2⟩ ht' he'

end WP.V5.Stage1.GeodesicNeighborhood
