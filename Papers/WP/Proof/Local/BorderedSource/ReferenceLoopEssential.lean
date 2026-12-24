import Papers.WP.Proof.Local.BorderedSource.ReferencePlanarLabels
import Papers.WP.Proof.Local.BorderedSource.ReferencePeripheralHomotopy
import Papers.WP.Proof.Topology.Clutching.FreePuncturedWinding
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.Hausdorff
import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic
import Papers.WP.Proof.Local.Joint.PrimitiveAxes

/-! A marked separating circle with two marks on each side is essential and
nonperipheral on the original reference. Winding tests distinguish the two
finite interior marks from every possible single peripheral center. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.ActualCuspCountProof
open WP.Topology.PlanarJordanBridge (circleParam)
open WP.ComplexPhaseHomotopy (PuncturedComplex)
open WP.Topology.SimpleLoopPrimitive (mapLoop)
open WP.Topology.FreePuncturedWinding

variable {R : CofiniteSurfaceGroup} {k : ℕ}
  (P : PeripheralSystem R.val (k+1)) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "Q" => FilledPoint l.group
local notation "e" => peripheralCuspClassEquiv R.val l P
local notation "center" => fun j => newPoint l.group (e j)
local notation "r" => center (Fin.last k)
local notation "T" => {p : Q // p ≠ r}

def oldInPlane (x : Old) : T :=
  ⟨oldPoint l.group x, by
    intro h
    change Sum.inl _ = Sum.inr _ at h
    cases h⟩

def labelInPlane (j : Fin k) : T :=
  ⟨center j.castSucc,fun h => Fin.castSucc_ne_last j ((peripheralCuspClassEquiv R.val l P).injective (Sum.inr.inj h))⟩

private theorem labelInPlane_injective : Function.Injective (labelInPlane P l) := by
  intro i j h
  exact Fin.castSucc_injective k ((peripheralCuspClassEquiv R.val l P).injective (Sum.inr.inj (congrArg Subtype.val h)))

local notation "z" => fun (E : T ≃ₜ ℂ) (x : Old) => E (oldInPlane P l x)
local notation "m" => fun (E : T ≃ₜ ℂ) (j : Fin k) => E (labelInPlane P l j)

theorem continuous_oldInPlane : Continuous (oldInPlane P l) :=
  (continuous_oldPoint l.group).subtype_mk _

private theorem continuous_z (E : T ≃ₜ ℂ) : Continuous (z E) :=
  E.continuous.comp (continuous_oldInPlane P l)

private theorem z_ne_m (E : T ≃ₜ ℂ) (x : Old) (j : Fin k) : z E x ≠ m E j := by
  intro h
  have he := congrArg Subtype.val (E.injective h)
  change Sum.inl _ = Sum.inr _ at he
  cases he

def shiftMap (E : T ≃ₜ ℂ) (i : Fin k) : C(Old,PuncturedComplex) :=
  ⟨fun x => ⟨z E x-m E i,sub_ne_zero.mpr (z_ne_m P l E x i)⟩,
    ((continuous_z P l E).sub continuous_const).subtype_mk _⟩

private def ratioMap (E : T ≃ₜ ℂ) (i j : Fin k) : C(Old,PuncturedComplex) :=
  ⟨fun x => ⟨(z E x-m E i)/(z E x-m E j),div_ne_zero (sub_ne_zero.mpr (z_ne_m P l E x i))
    (sub_ne_zero.mpr (z_ne_m P l E x j))⟩,
    (((continuous_z P l E).sub continuous_const).div ((continuous_z P l E).sub continuous_const)
      (fun x => sub_ne_zero.mpr (z_ne_m P l E x j))).subtype_mk _⟩

private theorem finite_center_shift_neighborhood (E : T ≃ₜ ℂ) (i j : Fin k) (hij : i ≠ j) :
    ∃ U : Set Q, IsOpen U ∧ center j.castSucc ∈ U ∧
      ∀ x : Old, oldPoint l.group x ∈ U →
        (shiftMap P l E i x).val ∈ ball (m E j-m E i) (‖m E j-m E i‖/2) := by
  let D := ball (m E j-m E i) (‖m E j-m E i‖/2)
  let V := (fun a : T => E a - m E i) ⁻¹' D
  have hD : 0 < ‖m E j-m E i‖/2 :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h =>
      hij ((labelInPlane_injective P l) (E.injective h.symm))))) (by norm_num)
  have hV : IsOpen V := (E.continuous.sub continuous_const).isOpen_preimage D isOpen_ball
  have ht : IsOpen ({p : Q | p ≠ r}) := isOpen_compl_singleton
  let U : Set Q := Subtype.val '' V
  refine ⟨U,ht.isOpenEmbedding_subtypeVal.isOpenMap V hV,⟨labelInPlane P l j,mem_ball_self hD,rfl⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hx
  change z E x - m E i ∈ D
  exact show oldInPlane P l x ∈ V from (Subtype.ext he : y = oldInPlane P l x) ▸ hy

private theorem root_ratio_neighborhood (E : T ≃ₜ ℂ) (i j : Fin k) :
    ∃ U : Set Q, IsOpen U ∧ r ∈ U ∧
      ∀ x : Old, oldPoint l.group x ∈ U → (ratioMap P l E i j x).val ∈ ball (1:ℂ) (1/2) := by
  let M : ℝ := ‖m E j‖ + 2 * ‖m E j - m E i‖ + 1
  let K : Set Q := (Subtype.val ∘ E.symm) '' closedBall (0:ℂ) M
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) M).image
    (continuous_subtype_val.comp E.symm.continuous)
  refine ⟨Kᶜ,hK.isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨b,_,he⟩
    exact (E.symm b).property he
  · intro x hx
    have heq : (E.symm (z E x)).val = oldPoint l.group x := by
      rw [E.symm_apply_apply]
      rfl
    have hZ : M < ‖z E x‖ := by
      apply lt_of_not_ge
      intro h
      exact hx ⟨z E x,by simpa only [mem_closedBall,dist_zero_right] using h,heq⟩
    have hLarge : 2 * ‖m E j-m E i‖ < ‖z E x-m E j‖ := by
      have hTri : ‖z E x‖ ≤ ‖z E x-m E j‖ + ‖m E j‖ := norm_le_norm_sub_add _ _
      dsimp only [M] at hZ
      linarith only [hTri,hZ]
    have hn : z E x-m E j ≠ 0 := sub_ne_zero.mpr (z_ne_m P l E x j)
    have he : (z E x-m E i)/(z E x-m E j)-1 = (m E j-m E i)/(z E x-m E j) := by
      field_simp
      ring
    change dist ((z E x-m E i)/(z E x-m E j)) (1:ℂ) < 1/2
    rw [dist_eq_norm,he,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hn)]
    linarith only [hLarge]

/-- A genuine marked circle around two finite original cusp centers and
outside a third finite mark has axial endpoint on the same PSL reference. -/
theorem reference_label_circle_deck_axial
    (E : T ≃ₜ ℂ) (f : ClosedLoop Old)
    (hCircle : ∀ t, z E (f.map t) = (circleParam (t:ℝ)).val)
    (i₁ i₂ j : Fin k) (hi : i₁ ≠ i₂)
    (h₁ : ‖m E i₁‖ < 1) (h₂ : ‖m E i₂‖ < 1) (hj : 1 < ‖m E j‖)
    (F : C(unitInterval,ℍ)) (hF : WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ F = f.map)
    (γ : l.group) (hEnd : F 1 = (γ : SL(2,ℝ)) • F 0) :
    IsAxial (l.equivalence γ : PSL2) := by
  by_contra hNon
  obtain ⟨a,hA⟩ := reference_nonaxial_loop_homotopic_near_one_cusp P l f F hF γ hEnd hNon
  revert hA
  refine Fin.lastCases ?_ (fun b => ?_) a
  · intro hA
    obtain ⟨U,hU,hr,hV⟩ := root_ratio_neighborhood P l E i₁ j
    obtain ⟨g,hg,hgU⟩ := hA U hU hr
    let B := ratioMap P l E i₁ j
    have hw : closedWinding (mapLoop B f) = closedWinding (mapLoop B g) :=
      closedWinding_eq_of_freelyHomotopic (mapLoop_freelyHomotopic B hg)
    have hzero : closedWinding (mapLoop B g) = 0 :=
      closedWinding_eq_zero_of_convex _ _ (convex_ball (1:ℂ) (1/2)) (by norm_num [Metric.mem_ball,dist_eq_norm])
        (fun t => hV (g.map t) (hgU t))
    have hone : closedWinding (mapLoop B f) = 1 := by
      apply closedWinding_eq_one_of_circle_fraction _ (m E i₁) 1 (-m E j) h₁
      · simpa only [norm_one,norm_neg] using hj
      · intro t
        change (z E (f.map t)-m E i₁)/(z E (f.map t)-m E j) = _
        simp only [hCircle,one_mul,sub_eq_add_neg]
    exact (by decide : (1:ℤ) ≠ 0) (hone.symm.trans (hw.trans hzero))
  · intro hA
    obtain ⟨i,hib,hIn⟩ : ∃ i : Fin k, i ≠ b ∧ ‖m E i‖ < 1 := by
      by_cases h : i₁ = b
      · exact ⟨i₂,fun he => hi (h.trans he.symm),h₂⟩
      · exact ⟨i₁,h,h₁⟩
    obtain ⟨U,hU,hb,hV⟩ := finite_center_shift_neighborhood P l E i b hib
    obtain ⟨g,hg,hgU⟩ := hA U hU hb
    let B := shiftMap P l E i
    have hw : closedWinding (mapLoop B f) = closedWinding (mapLoop B g) :=
      closedWinding_eq_of_freelyHomotopic (mapLoop_freelyHomotopic B hg)
    have hzero : closedWinding (mapLoop B g) = 0 := by
      apply closedWinding_eq_zero_of_convex _ _ (convex_ball _ _) _ (fun t => hV (g.map t) (hgU t))
      simp only [Metric.mem_ball,dist_eq_norm,zero_sub,norm_neg,not_lt]
      exact half_le_self (norm_nonneg _)
    have hone : closedWinding (mapLoop B f) = 1 := by
      apply closedWinding_eq_one_of_circle_fraction _ (m E i) 0 1 hIn (by simp)
      intro t
      change z E (f.map t)-m E i = _
      rw [hCircle,zero_mul,zero_add,div_one]
    exact (by decide : (1:ℤ) ≠ 0) (hone.symm.trans (hw.trans hzero))

/-- An actual prescribed labelled Jordan loop gives one genuine simple
primitive PSL axis on the same reference. Its traversal has winding exactly
one around each selected original finite cusp and zero around the others,
in the same planar chart that gave the deck word. -/
theorem actual_reference_geodesic_for_label_subset
    (hCap : ClosedPlanarBoundaryCapping)
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (hg : geometricGenus l.group hf = 0) (S : Finset (Fin k))
    (i₁ i₂ j : Fin k) (hi : i₁ ≠ i₂) (h₁ : i₁ ∈ S) (h₂ : i₂ ∈ S) (hj : j ∉ S) :
    ∃ (E : T ≃ₜ ℂ) (f g : ClosedLoop Old) (A : PSLAxis R.val),
      f.Simple ∧ g.Simple ∧ f.FreelyHomotopic g ∧
      InjOn (projection R.val ∘ A.axis) (Ico 0 A.period) ∧
      (∀ t, liftHomeomorph R.val l (g.map t) = projection R.val (A.axis ((t:ℝ)*A.period))) ∧
      (∃ F : C(unitInterval,ℍ),
        WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ F = f.map ∧
        F 1 = (A.deck : PSL2) • F 0) ∧
      (∀ i ∈ S, closedWinding (mapLoop (shiftMap P l E i) g) = 1) ∧
      (∀ i ∉ S, closedWinding (mapLoop (shiftMap P l E i) g) = 0) := by
  classical
  let J : Fin k ↪ {c : ParabolicCuspClass l.group // c ≠ e (Fin.last k)} :=
    { toFun := fun j => ⟨e j.castSucc,fun h => Fin.castSucc_ne_last j ((peripheralCuspClassEquiv R.val l P).injective h)⟩
      inj' := fun a b h => Fin.castSucc_injective k ((peripheralCuspClassEquiv R.val l P).injective (congrArg Subtype.val h)) }
  obtain ⟨E,f,hs,hCircle,_,hin,hout,F,γ,hF,hEnd⟩ :=
    actual_planar_reference_loop_for_cusp_subset l.group hCap hf hg (e (Fin.last k)) (S.map J)
  have hIn (i : Fin k) (h : i ∈ S) : ‖m E i‖ < 1 :=
    hin (J i) (Finset.mem_map.mpr ⟨i,h,rfl⟩)
  have hOut (i : Fin k) (h : i ∉ S) : 1 < ‖m E i‖ :=
    hout (J i) (fun hm => by
      obtain ⟨b,hb,he⟩ := Finset.mem_map.mp hm
      exact h (J.injective he ▸ hb))
  have hCircle' (t : unitInterval) : z E (f.map t) = (circleParam (t:ℝ)).val := hCircle t
  have hAx := reference_label_circle_deck_axial P l E f hCircle' i₁ i₂ j hi
    (hIn i₁ h₁) (hIn i₂ h₂) (hOut j hj) F hF γ hEnd
  have ha : 2 < |Matrix.trace (γ : SL(2,ℝ)).val| :=
    (isAxial_mk_iff (γ : SL(2,ℝ))).mp ((l.projects γ).symm ▸ hAx)
  have hp := primitive_of_simple_hyperbolic_lift l.group f hs F (congrFun hF) γ hEnd ha
  let p := primitiveAxis l.group γ ha hp
  let g := primitiveLoop l.group p
  have hfg : f.FreelyHomotopic g :=
    freelyHomotopic_primitiveLoop_of_lift l.group f F hF γ hEnd ha hp
  have hg' : g.Simple := primitiveLoop_simple_of_simple_lift l.group f hs F (congrFun hF) γ hEnd ha hp
  have hinj := simple_hyperbolicAxis_injOn l.group f hs F (congrFun hF) γ hEnd ha
  let A : PSLAxis R.val := {
    deck := l.equivalence γ
    axis := p.axis
    isometry := p.isometry
    period := p.period
    period_pos := p.period_pos
    translates := fun t => (lift_action R.val l γ _).trans (p.translates t)
    primitive := fun b n hn he => hp (l.equivalence.symm b) n hn (by
      apply l.equivalence.injective
      simpa only [map_pow,MulEquiv.apply_symm_apply] using he) }
  refine ⟨E,f,g,A,hs,hg',hfg,?_,?_,⟨F,hF,?_⟩,?_,?_⟩
  · intro s hS t hT he
    apply hinj hS hT
    apply (liftHomeomorph R.val l).injective
    exact he
  · intro t
    rfl
  · change F 1 = (l.equivalence γ : PSL2) • F 0
    rw [lift_action R.val l]
    exact hEnd
  · intro i hm
    rw [←closedWinding_eq_of_freelyHomotopic (mapLoop_freelyHomotopic (shiftMap P l E i) hfg)]
    apply closedWinding_eq_one_of_circle_fraction _ (m E i) 0 1 (hIn i hm) (by simp)
    intro t
    change z E (f.map t)-m E i = _
    rw [hCircle' t,zero_mul,zero_add,div_one]
  · intro i hm
    rw [←closedWinding_eq_of_freelyHomotopic (mapLoop_freelyHomotopic (shiftMap P l E i) hfg)]
    apply closedWinding_eq_zero_of_convex _ (closedBall (-m E i) 1) (convex_closedBall _ _) ?_ ?_
    · simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add,zero_add,not_le] using hOut i hm
    · intro t
      change dist (z E (f.map t)-m E i) (-m E i) ≤ 1
      rw [dist_eq_norm,sub_neg_eq_add,sub_add_cancel,hCircle' t]
      have hCircleNorm : ‖(circleParam (t:ℝ)).val‖ = 1 := by
        simpa only [mem_sphere,dist_zero_right] using (circleParam (t:ℝ)).property
      exact hCircleNorm.le

end WP.V5.Local.BorderedSource
