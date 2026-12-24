import Papers.WP.Proof.Geometry.ReflectedGeodesicCrossing

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
universe u
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.MetricDouble.CrossSeam

open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.Axial

variable {X : Type u} [MetricSpace X] (A : Set X) [Nonempty A]
variable (C : Set ℍ) (q : ℍ → X) (P : SL(2, ℝ)) (x : ℍ) (R : ℝ) (left : Bool)
local notation "D" => Metric.GlueSpace (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
local notation "L" => Metric.toGlueL (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
local notation "T" => Metric.toGlueR (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe

variable (hx : x ∈ range (conjugateAxis P)) (hR : 0 < R)
variable (hhalf : ∀ y ∈ ball x R, y ∈ C ↔ y ∈ frameHalfspace P left)
variable (hmetric : Isometry (fun y : ↥(ball x R ∩ C) => q y.val))
variable (hrange : range (fun y : ↥(ball x R ∩ C) => q y.val) = ball (q x) R)
variable (hboundary : ∀ y ∈ ball x R, y ∈ C → (q y ∈ A ↔ y ∈ range (conjugateAxis P)))

include hhalf in
lemma axis_mem_domain (y : ℍ) (hy : y ∈ ball x R) (haxis : y ∈ range (conjugateAxis P)) :
    y ∈ C := by
  apply (hhalf y hy).mpr
  have he := (frame_axis_iff P y).mp haxis
  cases left <;> simp only [frameHalfspace, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, he,
    le_refl]

include hx hhalf in
lemma reflected_outside_mem (y : ℍ) (hy : y ∈ ball x R) (hn : y ∉ C) :
    frameReflection P y ∈ C := by
  apply (hhalf _ ((frameReflection_ball P x hx R y).mpr hy)).mpr
  apply (frameReflection_halfspace P left y).mpr
  have hnside : y ∉ frameHalfspace P left := fun h => hn ((hhalf y hy).mpr h)
  cases left <;> simp only [frameHalfspace, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq,
    Bool.not_false, Bool.not_true] at hnside ⊢
  all_goals exact le_of_lt (lt_of_not_ge hnside)

include hx hhalf in
lemma domain_reflected_domain_axis (y : ℍ) (hy : y ∈ ball x R)
    (hyC : y ∈ C) (hyRC : frameReflection P y ∈ C) : y ∈ range (conjugateAxis P) := by
  apply (frame_axis_iff P y).mpr
  have h₁ := (hhalf y hy).mp hyC
  have h₂ := (hhalf _ ((frameReflection_ball P x hx R y).mpr hy)).mp hyRC
  cases left <;> simp only [frameHalfspace, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq,
    frameReflection_coordinate] at h₁ h₂
  all_goals linarith

include hx hR hhalf hmetric hrange hboundary in
/-- Near boundary points use the actual entire halfball image; far boundary points cannot
shorten the seam distance. The upper bound uses a genuine geodesic crossing witness. -/
theorem cross_distance_local (ρ : ℝ) (hρ : 0 < ρ) (hsmall : 4 * ρ < R)
    (a b : ℍ) (ha : a ∈ ball x ρ) (hb : b ∈ ball x ρ) (haC : a ∈ C) (hbC : b ∈ C) :
    dist (L (q a)) (T (q b)) = dist a (frameReflection P b) := by
  have hρR : ρ < R := by linarith
  have haR := ball_subset_ball hρR.le ha
  have hbR := ball_subset_ball hρR.le hb
  have hxR : x ∈ ball x R := mem_ball_self hR
  have hxC := axis_mem_domain C P x R left hhalf x hxR hx
  have hd (y z : ℍ) (hy : y ∈ ball x R) (hz : z ∈ ball x R)
      (hyC : y ∈ C) (hzC : z ∈ C) : dist (q y) (q z) = dist y z :=
    hmetric.dist_eq ⟨y, hy, hyC⟩ ⟨z, hz, hzC⟩
  obtain ⟨w, hwaxis, hadd, hmin⟩ := same_halfspace_reflected_distance P left a b
    ((hhalf a haR).mp haC) ((hhalf b hbR).mp hbC)
  have hshort : dist a (frameReflection P b) < 2 * ρ := by
    have ht := hmin x hx
    change dist a x < ρ at ha
    change dist b x < ρ at hb
    linarith
  have hwR : w ∈ ball x R := by
    have ht := dist_triangle w a x
    rw [dist_comm w a] at ht
    change dist w x < R
    have han : 0 ≤ dist b w := dist_nonneg
    change dist a x < ρ at ha
    linarith
  have hwC := axis_mem_domain C P x R left hhalf w hwR hwaxis
  have hwA := (hboundary w hwR hwC).mpr hwaxis
  rw [WP.Geometry.MetricDouble.cross_distance]
  apply le_antisymm
  · calc
      (⨅ t : A, dist (q a) t.val + dist (q b) t.val) ≤
          dist (q a) (q w) + dist (q b) (q w) :=
        ciInf_le (f := fun t : A => dist (q a) t.val + dist (q b) t.val)
          ⟨0, forall_mem_range.mpr (fun _ => add_nonneg dist_nonneg dist_nonneg)⟩ (⟨q w, hwA⟩ : A)
      _ = dist a (frameReflection P b) := by
        rw [hd a w haR hwR haC hwC, hd b w hbR hwR hbC hwC]
        exact hadd
  · apply le_ciInf
    intro t
    by_cases ht : dist t.val (q x) < R
    · have htball : t.val ∈ ball (q x) R := ht
      rw [← hrange] at htball
      obtain ⟨z, hz⟩ := htball
      change q z.val = t.val at hz
      have hzA : q z.val ∈ A := by rw [hz]; exact t.property
      have hzaxis := (hboundary z.val z.property.1 z.property.2).mp hzA
      rw [← hz, hd a z.val haR z.property.1 haC z.property.2,
        hd b z.val hbR z.property.1 hbC z.property.2]
      exact hmin z.val hzaxis
    · have hfar : R ≤ dist t.val (q x) := le_of_not_gt ht
      have hta := dist_triangle t.val (q a) (q x)
      have htb := dist_triangle t.val (q b) (q x)
      rw [dist_comm t.val (q a), hd a x haR hxR haC hxC] at hta
      rw [dist_comm t.val (q b), hd b x hbR hxR hbC hxC] at htb
      change dist a x < ρ at ha
      change dist b x < ρ at hb
      linarith

/-- Natural whole piecewise map: the second original copy receives the true reflected point. -/
def seamRawMap (y : ℍ) : D :=
  if y ∈ C then L (q y) else T (q (frameReflection P y))

include hx hR hhalf hmetric hrange hboundary in
theorem seamRawMap_isometry (ρ : ℝ) (hρ : 0 < ρ) (hsmall : 4 * ρ < R) :
    Isometry (fun y : ball x ρ => seamRawMap A C q P y.val) := by
  have hρR : ρ < R := by linarith
  have hL : Isometry L := Metric.toGlueL_isometry isometry_subtype_coe isometry_subtype_coe
  have hT : Isometry T := Metric.toGlueR_isometry isometry_subtype_coe isometry_subtype_coe
  have hd (a b : ℍ) (ha : a ∈ ball x R) (hb : b ∈ ball x R) (haC : a ∈ C) (hbC : b ∈ C) :
      dist (q a) (q b) = dist a b := hmetric.dist_eq ⟨a, ha, haC⟩ ⟨b, hb, hbC⟩
  have hcross := cross_distance_local A C q P x R left hx hR hhalf hmetric hrange hboundary
    ρ hρ hsmall
  apply Isometry.of_dist_eq
  intro a b
  have haR := ball_subset_ball hρR.le a.property
  have hbR := ball_subset_ball hρR.le b.property
  have haRR := (frameReflection_ball P x hx R a.val).mpr haR
  have hbRR := (frameReflection_ball P x hx R b.val).mpr hbR
  have haρ := (frameReflection_ball P x hx ρ a.val).mpr a.property
  have hbρ := (frameReflection_ball P x hx ρ b.val).mpr b.property
  by_cases haC : a.val ∈ C <;> by_cases hbC : b.val ∈ C
  · simp only [seamRawMap, ite_eq_left haC, ite_eq_left hbC, hL.dist_eq]
    exact hd a.val b.val haR hbR haC hbC
  · have hbRC := reflected_outside_mem C P x R left hx hhalf b.val hbR hbC
    simp only [seamRawMap, ite_eq_left haC, ite_eq_right hbC]
    rw [hcross a.val (frameReflection P b.val) a.property hbρ haC hbRC,
      frameReflection_involutive P b.val]
    rfl
  · have haRC := reflected_outside_mem C P x R left hx hhalf a.val haR haC
    simp only [seamRawMap, ite_eq_right haC, ite_eq_left hbC]
    rw [dist_comm, hcross b.val (frameReflection P a.val) b.property haρ hbC haRC,
      frameReflection_involutive P a.val, dist_comm]
    rfl
  · have haRC := reflected_outside_mem C P x R left hx hhalf a.val haR haC
    have hbRC := reflected_outside_mem C P x R left hx hhalf b.val hbR hbC
    simp only [seamRawMap, ite_eq_right haC, ite_eq_right hbC, hT.dist_eq]
    rw [hd _ _ haRR hbRR haRC hbRC, (frameReflection P).dist_eq]
    rfl

include hx hhalf hboundary in
theorem seamRawMap_reflected (y : ℍ) (hy : y ∈ ball x R) (hyC : y ∈ C) :
    seamRawMap A C q P (frameReflection P y) = T (q y) := by
  by_cases hyRC : frameReflection P y ∈ C
  · have hyaxis := domain_reflected_domain_axis C P x R left hx hhalf y hy hyC hyRC
    have hfix := (frameReflection_fixed_iff P y).mpr hyaxis
    have hyA := (hboundary y hy hyC).mpr hyaxis
    rw [seamRawMap, ite_eq_left hyRC, hfix]
    exact congrFun (Metric.toGlue_commute (Φ := (Subtype.val : A → X))
      (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe) ⟨q y, hyA⟩
  · rw [seamRawMap, ite_eq_right hyRC, frameReflection_involutive P y]

include hhalf hboundary in
theorem seamRawMap_axis (y : ℍ) (hy : y ∈ ball x R)
    (hyaxis : y ∈ range (conjugateAxis P)) :
    seamRawMap A C q P y = L (q y) ∧ L (q y) = T (q y) := by
  have hyC := axis_mem_domain C P x R left hhalf y hy hyaxis
  have hyA := (hboundary y hy hyC).mpr hyaxis
  refine ⟨?_, ?_⟩
  · rw [seamRawMap, ite_eq_left hyC]
  · exact congrFun (Metric.toGlue_commute (Φ := (Subtype.val : A → X))
      (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe) ⟨q y, hyA⟩

include hx hR hhalf hmetric hrange hboundary in
/-- The natural piecewise map restricted to the genuine two open balls. -/
def seamBallMap (ρ : ℝ) (hρ : 0 < ρ) (hsmall : 4 * ρ < R) :
    ball x ρ → ball (L (q x)) ρ := fun y => ⟨seamRawMap A C q P y.val, by
  have hxC := axis_mem_domain C P x R left hhalf x (mem_ball_self hR) hx
  have hi := seamRawMap_isometry A C q P x R left hx hR hhalf hmetric hrange hboundary
    ρ hρ hsmall
  have hd := hi.dist_eq y ⟨x, mem_ball_self hρ⟩
  change dist (seamRawMap A C q P y.val) (seamRawMap A C q P x) = dist y.val x at hd
  have hxmap : seamRawMap A C q P x = L (q x) := by rw [seamRawMap, ite_eq_left hxC]
  rw [hxmap] at hd
  change dist (seamRawMap A C q P y.val) (L (q x)) < ρ
  rw [hd]
  exact y.property⟩

include hx hR hhalf hmetric hrange hboundary in
theorem seamBallMap_isometry (ρ : ℝ) (hρ : 0 < ρ) (hsmall : 4 * ρ < R) :
    Isometry (seamBallMap A C q P x R left hx hR hhalf hmetric hrange hboundary ρ hρ hsmall) := by
  apply Isometry.of_dist_eq
  intro a b
  exact (seamRawMap_isometry A C q P x R left hx hR hhalf hmetric hrange hboundary
    ρ hρ hsmall).dist_eq a b

include hx hR hhalf hmetric hrange hboundary in
/-- Whole onto statement: the exact old two-side cover and old entire halfball image suffice. -/
theorem seamBallMap_surjective (ρ : ℝ) (hρ : 0 < ρ) (hsmall : 4 * ρ < R) :
    Function.Surjective
      (seamBallMap A C q P x R left hx hR hhalf hmetric hrange hboundary ρ hρ hsmall) := by
  have hρR : ρ < R := by linarith
  have hxR : x ∈ ball x R := mem_ball_self hR
  have hxC := axis_mem_domain C P x R left hhalf x hxR hx
  have hxA := (hboundary x hxR hxC).mpr hx
  have htriangle : L (q x) = T (q x) :=
    congrFun (Metric.toGlue_commute (Φ := (Subtype.val : A → X))
      (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe) ⟨q x, hxA⟩
  have hL : Isometry L := Metric.toGlueL_isometry isometry_subtype_coe isometry_subtype_coe
  have hT : Isometry T := Metric.toGlueR_isometry isometry_subtype_coe isometry_subtype_coe
  have hlift (v : X) (hv : v ∈ ball (q x) ρ) :
      ∃ z : ball x ρ, z.val ∈ C ∧ q z.val = v := by
    have hvR := ball_subset_ball hρR.le hv
    rw [← hrange] at hvR
    obtain ⟨z, hz⟩ := hvR
    change q z.val = v at hz
    have hd := hmetric.dist_eq z ⟨x, hxR, hxC⟩
    change dist (q z.val) (q x) = dist z.val x at hd
    rw [hz] at hd
    have hzρ : z.val ∈ ball x ρ := by
      change dist z.val x < ρ
      rw [← hd]
      exact hv
    exact ⟨⟨z.val, hzρ⟩, z.property.2, hz⟩
  intro w
  have hw : w.val ∈ range L ∪ range T := by rw [whole_cover]; trivial
  rcases hw with ⟨v, hv⟩ | ⟨v, hv⟩
  · have hvρ : v ∈ ball (q x) ρ := by
      have ht := w.property
      change dist w.val (L (q x)) < ρ at ht
      rw [← hv, hL.dist_eq] at ht
      exact ht
    obtain ⟨z, hzC, hz⟩ := hlift v hvρ
    refine ⟨z, Subtype.ext ?_⟩
    change seamRawMap A C q P z.val = w.val
    rw [seamRawMap, ite_eq_left hzC, hz]
    exact hv
  · have hvρ : v ∈ ball (q x) ρ := by
      have ht := w.property
      change dist w.val (L (q x)) < ρ at ht
      rw [← hv, htriangle, hT.dist_eq] at ht
      exact ht
    obtain ⟨z, hzC, hz⟩ := hlift v hvρ
    refine ⟨⟨frameReflection P z.val, (frameReflection_ball P x hx ρ z.val).mpr z.property⟩,
      Subtype.ext ?_⟩
    change seamRawMap A C q P (frameReflection P z.val) = w.val
    rw [seamRawMap_reflected A C q P x R left hx hhalf hboundary z.val
      (ball_subset_ball hρR.le z.property) hzC, hz]
    exact hv

include hx hR hhalf hmetric hrange hboundary in
/-- Genuine whole metric equivalence of the original full H ball and actual double ball. -/
def seamChart (ρ : ℝ) (hρ : 0 < ρ) (hsmall : 4 * ρ < R) :
    ball x ρ ≃ᵢ ball (L (q x)) ρ where
  toEquiv := Equiv.ofBijective
    (seamBallMap A C q P x R left hx hR hhalf hmetric hrange hboundary ρ hρ hsmall)
    ⟨(seamBallMap_isometry A C q P x R left hx hR hhalf hmetric hrange hboundary
      ρ hρ hsmall).injective,
      seamBallMap_surjective A C q P x R left hx hR hhalf hmetric hrange hboundary ρ hρ hsmall⟩
  isometry_toFun := seamBallMap_isometry A C q P x R left hx hR hhalf hmetric hrange hboundary
    ρ hρ hsmall

include hx hR hhalf hmetric hrange hboundary in
theorem seamChart_whole_forward (ρ : ℝ) (hρ : 0 < ρ) (hsmall : 4 * ρ < R) :
    (fun y : ball x ρ =>
      (seamChart A C q P x R left hx hR hhalf hmetric hrange hboundary ρ hρ hsmall y).val) =
        (fun y : ball x ρ => seamRawMap A C q P y.val) := rfl

include hx hR hhalf hmetric hrange hboundary in
/-- The true inverse is completely characterized on every point of the explicit piecewise map. -/
theorem seamChart_inverse_graph (ρ : ℝ) (hρ : 0 < ρ) (hsmall : 4 * ρ < R)
    (w : ball (L (q x)) ρ) (y : ball x ρ) :
    (seamChart A C q P x R left hx hR hhalf hmetric hrange hboundary ρ hρ hsmall).symm w = y ↔
      w.val = seamRawMap A C q P y.val := by
  rw [IsometryEquiv.symm_apply_eq]
  exact Subtype.ext_iff

end WP.Geometry.MetricDouble.CrossSeam
