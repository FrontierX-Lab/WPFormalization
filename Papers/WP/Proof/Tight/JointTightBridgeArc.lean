import Papers.WP.Proof.Tight.JointTightBridge
import Papers.WP.Proof.Tight.JointTightShortArc
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualReturningCornerTightening
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualSameShoreCornerCarrier

/-! A lift stabilizing the chamber separates the two boundary circles
even when their images on the original surface agree. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightBridgeArc
open Set Function Metric
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Local.ParabolicCut WP.V5.Local.CoreSL
open WP.V5.Local.BasedCarrier WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.FN WP.V5.Local.BorderedSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {Γ : SurfaceGroup} {m : ℕ} (A : Fin m → PSLAxis Γ) (ha : IsSimpleCut Γ A)
  (c : Vertex Γ A)

/-- A noncommutative word represented by a simple loop on the chamber quotient. -/
def Clean (d : Deck Γ) : Prop :=
  d • c = c ∧
  (IsAxial (d : PSL2) →
    (∀ e : Deck Γ, e • c = c → ∀ n : ℕ, 2 ≤ n → e ^ n ≠ d) ∧
    ∀ e : Deck Γ, e • c = c → ∀ z w : ℍ,
      z ∈ axisSet (d : PSL2) → w ∈ axisSet (d : PSL2) →
      (e : PSL2) • z = w → ∃ n : ℤ, e = d ^ n)

theorem wall_group (E : LiftedWall Γ A) (u : PSLAxis Γ) (hu : range u.axis = E.val) :
    CutTree.wallStabilizer Γ A E = Subgroup.zpowers u.deck := by
  obtain ⟨i,d,h⟩ := E.property
  let g := d * (A i).deck * d⁻¹
  have he : CutTree.wallStabilizer Γ A E = Subgroup.zpowers g :=
    wallStabilizer_eq_primitive_zpowers Γ A E i d h
  have hm : u.deck ∈ CutTree.wallStabilizer Γ A E := by
    rw [mem_wallStabilizer_iff_move]
    apply Subtype.ext
    change (fun z : ℍ => (u.deck : PSL2) • z) '' E.val = E.val
    rw [← hu, ← range_comp]
    ext z
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨s + u.period, (u.translates s).symm⟩
    · rintro ⟨s,rfl⟩
      refine ⟨s - u.period, ?_⟩
      change (u.deck : PSL2) • u.axis (s - u.period) = _
      rw [u.translates, sub_add_cancel]
  rw [he] at hm ⊢
  obtain ⟨m,hm⟩ := hm
  rcases FreeLoops.eq_or_inv_of_primitive_zpow g u.deck u.primitive m hm.symm with hx|hx
  · rw [hx]
  · rw [hx,Subgroup.zpowers_inv]

include ha in
theorem fixes (E : LiftedWall Γ A) (u : PSLAxis Γ) (hu : range u.axis = E.val)
    (hE : E.val ⊆ frontier (CutTree.componentRegion Γ A c)) : u.deck • c = c :=
  wallStabilizer_fixes_chamber Γ A ha E u.deck
    (by rw [wall_group A E u hu]; exact Subgroup.mem_zpowers _) c hE

theorem meet (E F : LiftedWall Γ A) (x y : ℍ) (hx : x ∈ E.val) (hy : y ∈ F.val)
    (g : Deck Γ) (h : (g : PSL2) • x = y) (hs : IsSimpleCut Γ A) :
    moveWall Γ A g E = F := by
  by_contra ne
  exact disjoint_left.mp (native_lifted_walls_disjoint Γ A hs ne) ⟨x,hx,h⟩ hy

theorem axis_powers_shift (Gamma : SurfaceGroup) (a : PSLAxis Gamma) (n : ℤ) (t : ℝ) :
    (a.deck ^ n : Deck Gamma) • a.axis t = a.axis (t + n * a.period) := by
  have general (g : Deck Gamma) (p : ℝ) (h : ∀ s, g • a.axis s = a.axis (s + p))
      (k : ℕ) : ∀ s : ℝ, (g ^ k : Deck Gamma) • a.axis s = a.axis (s + k * p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro s
      rw [pow_succ', mul_smul, ih, h, Nat.cast_succ]
      congr 1
      ring
  cases n with
  | ofNat k => simpa using general a.deck a.period a.translates k t
  | negSucc k =>
    have hi (s : ℝ) : (a.deck⁻¹ : Deck Gamma) • a.axis s =
        a.axis (s + -a.period) := by
      apply (isometry_smul ℍ (a.deck : PSL2)).injective
      change (a.deck : PSL2) • ((a.deck : PSL2)⁻¹ • a.axis s) =
        (a.deck : PSL2) • a.axis (s - a.period)
      rw [smul_inv_smul]
      rw [a.translates, sub_add_cancel]
    rw [zpow_negSucc,←inv_pow]
    simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_mul, mul_neg] using
      general a.deck⁻¹ (-a.period) hi (k+1) t

include ha in
theorem inject (E : LiftedWall Γ A) (u : PSLAxis Γ) (hu : range u.axis = E.val)
    (b s t : ℝ) (hs : s ∈ Ico 0 u.period) (ht : t ∈ Ico 0 u.period)
    (g : Deck Γ) (h : (g : PSL2) • u.axis (b + s) = u.axis (b + t)) : s = t := by
  have hm : g ∈ CutTree.wallStabilizer Γ A E :=
    (mem_wallStabilizer_iff_move Γ A E g).mpr
      (meet A E E _ _ (hu ▸ mem_range_self _) (hu ▸ mem_range_self _) g h ha)
  rw [wall_group A E u hu] at hm
  obtain ⟨n,rfl⟩ := hm
  change (u.deck ^ n : Deck Γ) • u.axis (b + s) = _ at h
  rw [axis_powers_shift] at h
  have hh := u.isometry.injective h
  have hn : (n : ℝ) < 1 := by
    apply (mul_lt_mul_iff_left₀ u.period_pos).mp
    linarith [hs.1,ht.2]
  have hn' : (-1 : ℝ) < n := by
    apply (mul_lt_mul_iff_left₀ u.period_pos).mp
    linarith [hs.2,ht.1]
  have hz : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn
    have h2 : -1 < n := by exact_mod_cast hn'
    omega
  rw [hz,Int.cast_zero,zero_mul,add_zero] at hh
  exact add_left_cancel hh

theorem away (E : LiftedWall Γ A) {x z : ℍ} (hx : x ∈ CutTree.cutOpen Γ A)
    (hz : z ∈ E.val) (g : Deck Γ) (h : (g : PSL2) • x = z) : False := by
  obtain ⟨i,d,he⟩ := E.property
  rw [he] at hz
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hz
  apply hx
  exact mem_iUnion.mpr ⟨i, (A i).axis t, mem_range_self t,
    (projection_eq_iff Γ _ _).mpr ⟨g⁻¹ * d, by
      change (g⁻¹ * d) • (A i).axis t = x
      rw [mul_smul, ← show g • x = d • (A i).axis t from h, inv_smul_smul]⟩⟩

theorem displacement (u : PSLAxis Γ) (z : ℍ) (hz : z ∈ range u.axis)
    (d : Deck Γ) (hd : d = u.deck ∨ d = u.deck⁻¹) :
    dist z ((d : PSL2) • z) = u.period := by
  obtain ⟨t,rfl⟩ := hz
  have he : dist (u.axis t) ((u.deck : PSL2) • u.axis t) = u.period := by
    rw [u.translates, u.isometry.dist_eq, Real.dist_eq, sub_add_cancel_left, abs_neg,
      abs_of_pos u.period_pos]
  rcases hd with rfl|rfl
  · exact he
  · rw [Subgroup.coe_inv, ← (isometry_smul ℍ (u.deck : PSL2)).dist_eq]
    simpa only [smul_inv_smul, dist_comm] using he

theorem bound (u v : PSLAxis Γ) (a : ℝ → ℍ) (hi : Isometry a) (s : ℝ) (hs : 0 < s)
    (hx : a 0 ∈ range u.axis) (hy : a s ∈ range v.axis)
    (e f : Deck Γ) (he : e = u.deck ∨ e = u.deck⁻¹) (hf : f = v.deck ∨ f = v.deck⁻¹) :
    physicalLength ((f * e : Deck Γ) : PSL2) ≤ u.period + v.period + 2 * s := by
  have h := hi.dist_eq 0 s
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_pos hs] at h
  have he' := displacement u _ hx e he
  have hf' := displacement v _ hy f hf
  refine le_trans (csInf_le ?_ (mem_range_self (f := fun z : ℍ =>
      dist z (((f * e : Deck Γ) : PSL2) • z)) (a 0))) ?_
  · exact ⟨0,by rintro _ ⟨z,rfl⟩; exact dist_nonneg⟩
  rw [Subgroup.coe_mul, mul_smul]
  calc
    _ ≤ dist (a 0) (a s) + dist (a s) ((f : PSL2) • a s) +
        dist ((f : PSL2) • a s) ((f : PSL2) • (e : PSL2) • a 0) :=
      (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ = s + v.period + dist (a s) ((e : PSL2) • a 0) := by
      rw [h,hf',(isometry_smul ℍ (f : PSL2)).dist_eq]
    _ ≤ u.period + v.period + 2 * s := by
      linarith [dist_triangle (a s) (a 0) ((e : PSL2) • a 0), dist_comm (a s) (a 0)]

section Lift

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (p : Δ →* Deck Γ)
    (inj : Injective p)
    (move : ∀ (g : Δ) (z : ℍ), (p g : PSL2) • z = g • z)
    (quot : ∀ g : Δ, (QuotientGroup.mk (g : SL(2, ℝ)) : PSL2) = (p g : PSL2))
    (stab : ∀ d : Deck Γ, d • c = c ↔ ∃ g, p g = d)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
include move in
theorem transfer {z w : ℍ}
    (h : WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ z =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ w) :
    ∃ g : Δ, (p g : PSL2) • z = w := by
  obtain ⟨g,hg⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Δ _ _).mp h
  exact ⟨g, (move g z).trans hg⟩

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
include move stab in
theorem separate (E F : LiftedWall Γ A)
    (hd : ∀ g : Deck Γ, g • c = c → moveWall Γ A g E ≠ F)
    (hs : IsSimpleCut Γ A) {x y : ℍ} (hx : x ∈ E.val) (hy : y ∈ F.val) :
    WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ x ≠
      WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ y := by
  intro h
  obtain ⟨g,hg⟩ := transfer Δ p move h
  exact hd (p g) ((stab _).mpr ⟨_,rfl⟩) (meet A E F x y hx hy (p g) hg hs)

include inj move quot stab in
theorem clean (d : Δ) (hd : TightBridge.Drawn Δ d) : Clean A c (p d) := by
  refine ⟨(stab _).mpr ⟨_, rfl⟩, ?_⟩
  intro hax
  obtain ⟨f,hs,F,hF,hend⟩ := hd
  have hh := (isAxial_mk_iff d).mp ((quot d).symm ▸ hax)
  have hp := FreeLoops.primitive_of_simple_hyperbolic_lift Δ f hs F
    (congrFun hF) d hend hh
  constructor
  · intro e he n hn hen
    obtain ⟨g, rfl⟩ := (stab _).mp he
    exact hp g n hn (inj (by rw [map_pow, hen]))
  intro e he z w hz hw heq
  obtain ⟨g, rfl⟩ := (stab _).mp he
  have hr : axisSet (p d : PSL2) = range (hyperbolicAxis d hh) :=
    axisSet_eq_range _ _ (isometry_hyperbolicAxis d hh) _ (translationLength_pos d hh)
      (fun t => by rw [move]; exact hyperbolicAxis_translates d hh t)
  rw [hr] at hz hw
  obtain ⟨s,rfl⟩ := hz
  obtain ⟨t,rfl⟩ := hw
  rw [move] at heq
  obtain ⟨n,hn⟩ := FreeLoops.simple_axis_intersection_deck_power Δ f hs F
    (congrFun hF) d hend hh hp g t s heq.symm
  exact ⟨n,by rw [hn,map_zpow]⟩

local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
include ha move stab in
theorem line (E : LiftedWall Γ A) (u : PSLAxis Γ) (hu : range u.axis = E.val)
    (hE : E.val ⊆ frontier (CutTree.componentRegion Γ A c)) (x : ℍ) (hx : x ∈ E.val) :
    ∃ (v : ℝ → ℍ) (d : Δ), Isometry v ∧ v 0 = x ∧ v u.period = d • v 0 ∧
      InjOn (π₀ ∘ v) (Ico 0 u.period) ∧ range v = E.val ∧ p d = u.deck := by
  obtain ⟨b,rfl⟩ : x ∈ range u.axis := hu.symm ▸ hx
  obtain ⟨d,hd⟩ := (stab _).mp (fixes A ha c E u hu hE)
  refine ⟨fun s => u.axis (b + s),d,u.isometry.comp (isometry_add_left b),
    by simp, ?_, ?_, ?_, hd⟩
  · change u.axis (b + u.period) = d • u.axis (b + 0)
    rw [← move,hd,add_zero,u.translates]
  · intro s hs t ht he
    obtain ⟨g,hg⟩ := transfer Δ p move he
    exact inject A ha E u hu b s t hs ht _ hg
  rw [← hu]
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    exact mem_range_self _
  · rintro ⟨s,rfl⟩
    exact ⟨s - b,by simp⟩

set_option maxHeartbeats 1000000 in
-- Resolve both wall projections in the chamber stabilizer before reading the boundary.
include ha inj move quot stab in
theorem inside (E F : LiftedWall Γ A) (hd : ∀ d : Deck Γ, d • c = c → moveWall Γ A d E ≠ F)
    (a : ℝ → ℍ) (s : ℝ) (hi : Isometry a) (hs : 0 < s)
    (hx : a 0 ∈ E.val) (hy : a s ∈ F.val)
    (ho : ∀ t ∈ Ioo 0 s, a t ∈ CutTree.cutOpen Γ A)
    (ha' : InjOn (projection Γ ∘ a) (Ico 0 s))
    (hE : E.val ⊆ frontier (CutTree.componentRegion Γ A c))
    (hF : F.val ⊆ frontier (CutTree.componentRegion Γ A c))
    (u v : PSLAxis Γ) (hu : range u.axis = E.val) (hv : range v.axis = F.val) :
    ∃ e f : Deck Γ, (e = u.deck ∨ e = u.deck⁻¹) ∧ (f = v.deck ∨ f = v.deck⁻¹) ∧
      Clean A c (f * e) := by
  obtain ⟨w,g,hw,h₀,hg,hw',hr,hg'⟩ := line A ha c Δ p move stab E u hu hE _ hx
  obtain ⟨y,j,hy',h₁,hj,hj',hy₀,hj₀⟩ := line A ha c Δ p move stab F v hv hF _ hy
  have he {x y : ℍ} (hx : x ∈ E.val) (hy : y ∈ F.val) :=
    separate A c Δ p move stab E F hd ha hx hy
  have hDis : Disjoint (range (π₀ ∘ w)) (range (π₀ ∘ y)) := by
    rw [range_comp,range_comp,hr,hy₀]
    exact disjoint_left.mpr (by
      rintro _ ⟨b,hb,rfl⟩ ⟨k,hk,h⟩
      exact he hb hk h.symm)
  have hAway : Disjoint ((π₀ ∘ a) '' Ioo 0 s) (range (π₀ ∘ w) ∪ range (π₀ ∘ y)) := by
    rw [range_comp,range_comp,hr,hy₀]
    apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ (⟨z,hz,h⟩|⟨z,hz,h⟩)
    · obtain ⟨d,hg⟩ := transfer Δ p move h.symm
      exact away A E (ho _ ht) hz _ hg
    · obtain ⟨d,hg⟩ := transfer Δ p move h.symm
      exact away A F (ho _ ht) hz _ hg
  have hpair (b : ℝ) (hb : b ∈ Ico 0 s) : π₀ (a b) ≠ π₀ (a s) := by
    intro h
    rcases hb.1.eq_or_lt with rfl|hp
    · exact he hx hy h
    obtain ⟨d,hg⟩ := transfer Δ p move h
    exact away A F (ho _ ⟨hp,hb.2⟩) hy _ hg
  have hInj : InjOn (π₀ ∘ a) (Icc 0 s) := by
    intro b hb d hd heq
    rcases hb.2.eq_or_lt with rfl|hb'
    · exact hd.2.eq_or_lt.resolve_right (fun h => hpair d ⟨hd.1,h⟩ heq.symm) |>.symm
    rcases hd.2.eq_or_lt with rfl|hd'
    · exact (hpair _ ⟨hb.1,hb'⟩ heq).elim
    obtain ⟨g,hg⟩ := transfer Δ p move heq
    exact ha' ⟨hb.1,hb'⟩ ⟨hd.1,hd'⟩ ((projection_eq_iff Γ _ _).mpr ⟨p g, hg⟩)
  obtain ⟨e,f,he',hf',h⟩ := TightBridge.connect Δ w y a hw hy' hi u.period v.period s
    u.period_pos v.period_pos hs g j hg hj hw' hj' hDis hInj h₀ h₁ hAway
  refine ⟨p e,p f,?_,?_,by rw [← map_mul]; exact clean A c Δ p inj move quot stab _ h⟩
  · rcases he' with rfl|rfl <;> simp [hg']
  · rcases hf' with rfl|rfl <;> simp [hj₀]

end Lift

include ha in
theorem product (E F : LiftedWall Γ A) (hd : ∀ d : Deck Γ, d • c = c → moveWall Γ A d E ≠ F)
    (a : ℝ → ℍ) (s : ℝ) (hi : Isometry a) (hs : 0 < s)
    (hx : a 0 ∈ E.val) (hy : a s ∈ F.val)
    (ho : ∀ t ∈ Ioo 0 s, a t ∈ CutTree.cutOpen Γ A)
    (ha' : InjOn (projection Γ ∘ a) (Ico 0 s))
    (hE : E.val ⊆ frontier (CutTree.componentRegion Γ A c))
    (hF : F.val ⊆ frontier (CutTree.componentRegion Γ A c))
    (u v : PSLAxis Γ) (hu : range u.axis = E.val) (hv : range v.axis = F.val) :
    ∃ e f : Deck Γ, (e = u.deck ∨ e = u.deck⁻¹) ∧ (f = v.deck ∨ f = v.deck⁻¹) ∧
      physicalLength ((f * e : Deck Γ) : PSL2) ≤ u.period + v.period + 2 * s ∧
      Clean A c (f * e) := by
  let l := classicalLift (Deck Γ) Γ.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) Γ.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) Γ.property.2
  let T := (MulAction.stabilizer (Deck Γ) c).comap l.equivalence.toMonoidHom
  let Δ := T.map l.group.subtype
  have h : Δ ≤ l.group := by
    rintro _ ⟨k,_,rfl⟩
    exact k.property
  let _ : DiscreteTopology Δ := SubgroupLoops.discrete_of_le Δ l.group h
  let _ : IsCancelSMul Δ ℍ := SubgroupLoops.free_of_le Δ l.group h
  let p : Δ →* Deck Γ := l.equivalence.toMonoidHom.comp (Subgroup.inclusion h)
  have hInj : Injective p := l.equivalence.injective.comp (Subgroup.inclusion_injective h)
  have hMove (g : Δ) (z : ℍ) : (p g : PSL2) • z = g • z :=
    CoherentLift.lift_action (Deck Γ) l (Subgroup.inclusion h g) z
  have hQuot (g : Δ) : (QuotientGroup.mk (g : SL(2, ℝ)) : PSL2) = (p g : PSL2) :=
    l.projects (Subgroup.inclusion h g)
  have hStab (d : Deck Γ) : d • c = c ↔ ∃ g, p g = d := by
    constructor
    · intro hdc
      let b := l.equivalence.symm d
      have hb : b ∈ T := by
        change l.equivalence b • c = c
        rwa [show l.equivalence b = d from l.equivalence.apply_symm_apply d]
      exact ⟨⟨b,⟨b,hb,rfl⟩⟩,l.equivalence.apply_symm_apply d⟩
    · rintro ⟨⟨_,b,hb,rfl⟩,rfl⟩
      exact hb
  obtain ⟨e,f,he,hf,hg⟩ := inside A ha c Δ p hInj hMove hQuot hStab E F hd a s hi hs hx hy
    ho ha' hE hF u v hu hv
  refine ⟨e,f,he,hf,?_,hg⟩
  exact bound u v a hi s hs (hu.symm ▸ hx) (hv.symm ▸ hy) e f he hf

end WP.V5.GenuineChildCut.TightBridgeArc
end
