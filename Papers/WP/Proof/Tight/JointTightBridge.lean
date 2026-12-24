import Papers.WP.Proof.Critical.ShortConfigurationRecordingFrontierLoops
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConnectingSpine
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualReturningCornerWalk
import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic

/-! Read the deck endpoint of the third boundary of a connecting arc.
The two waist lifts and the connector are specified in the same universal cover. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightBridge
open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Critical.ShortConfiguration
open WP.External.ShortRegularNeighborhoodGeometry WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.ExteriorArc WP.V5.Stage1.GeodesicNeighborhood
open WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.SupportRelativeCandidate
open scoped UpperHalfPlane MatrixGroups _root_.Classical unitInterval

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A simple closed curve with this literal deck as the end of a lift. -/
def Drawn (d : Γ) : Prop :=
  ∃ f : ClosedLoop (OrbitSurface Γ), f.Simple ∧ ∃ F : C(I, ℍ),
    OrbitSurface.projection Γ ∘ F = f.map ∧ F 1 = d • F 0

section Walk

variable (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (c : D.rotation.BoundaryCycle N)

def Segment (x : NetworkDart N) (z w : ℍ) : Prop :=
  ∃ P : C(I, ℍ), P 0 = z ∧ P 1 = w ∧
    ∀ t : I, dartPoint N (x,t) = OrbitSurface.projection Γ (P t)

local notation "r" => D.rotation
local notation "size" => ((r).cycleDarts N c).card
local notation "idx" => Fin (size)
local notation "nxt" => cycleDartNext N (r) c
local notation "edge" j:max => (cycleDartEquiv N (r) c j).val
local notation "param" => cycleSegmentParameter N (r) c
local notation "C₀" => WP.Topology.FiniteCyclicInterval.classics
local notation "W₀" => cycleClosedLoop N (r) (C₀) c

def wraps (j : idx) : ℕ := if j.val + 1 < size then 0 else 1

omit [IsCancelSMul Γ ℍ] in
theorem wrap_eq (h : size = 4) (j : idx) :
    (nxt j).val + 4 * wraps Γ N D c j = j.val + 1 := by
  unfold wraps
  change (j.val + 1) % size + _ = _
  simp only [h]
  split <;> omega

omit [IsCancelSMul Γ ℍ] in
theorem parameter_end (F : C(I, ℍ)) (d : Γ) (hd : F 1 = d • F 0) (j : idx) :
    F (param j 1) = (d ^ wraps Γ N D c j) • F (param (nxt j) 0) := by
  unfold wraps
  split
  next h =>
    rw [pow_zero, one_smul]
    congr 1
    apply Subtype.ext
    simp [cycleSegmentParameter, cycleDartNext, Nat.mod_eq_of_lt h]
  next h =>
    have he : j.val + 1 = size := by omega
    have h₁ : param j 1 = 1 := by
      apply Subtype.ext
      have hpos : (0 : ℝ) < size := by exact_mod_cast cycleDarts_card_pos N (r) c
      change ((j.val : ℝ) + 1) / (size : ℝ) = 1
      rw [← Nat.cast_add_one, he, div_self hpos.ne']
    have h₀ : param (nxt j) 0 = 0 := by
      apply Subtype.ext
      simp [cycleSegmentParameter, cycleDartNext, he]
    rw [h₁, h₀, pow_one, hd]

theorem step (F : C(I, ℍ)) (d : Γ)
    (hF : OrbitSurface.projection Γ ∘ F = (NeighborhoodData.walkLoop N D (W₀)).map)
    (hd : F 1 = d • F 0) (j : idx) {x : NetworkDart N} (hj : edge j = x)
    {z w : ℍ} (h : Segment Γ N x z w) (a : ℕ) (g : Γ)
    (ha : (d ^ a) • F (param j 0) = g • z) :
    (d ^ (a + wraps Γ N D c j)) • F (param (nxt j) 0) = g • w := by
  obtain ⟨P,h₀,h₁,hP⟩ := h
  have hp : Continuous (param j) := by
    unfold cycleSegmentParameter
    fun_prop
  have hc : OrbitSurface.projection Γ ∘ (fun t => (d ^ a) • F (param j t)) =
      OrbitSurface.projection Γ ∘ (fun t => g • P t) := by
    funext t
    simp only [Function.comp_apply, OrbitSurface.projection_smul]
    refine (congrFun hF _).trans ?_
    change boundaryWalk N (r) ((W₀).map (param j t)) = _
    rw [cycleClosedLoop_segment, hj]
    exact hP t
  have he := (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
    ((isometry_smul ℍ ((d ^ a : Γ) : SL(2, ℝ))).continuous.comp (F.continuous.comp hp))
    ((isometry_smul ℍ (g : SL(2, ℝ))).continuous.comp P.continuous) hc 0 (by
      change (d ^ a) • F (param j 0) = g • P 0
      rw [h₀, ha])
  rw [pow_add, mul_smul, ← parameter_end Γ N D c F d hd, ← h₁]
  exact congrFun he 1

theorem four {x y z w : NetworkDart N} (hc : size = 4) (hx : x ∈ (r).cycleDarts N c)
    (hxy : (r).face N x = y) (hyz : (r).face N y = z)
    (hzw : (r).face N z = w) (hwx : (r).face N w = x)
    (p q : ℍ) (a b : Γ) (h₁ : Segment Γ N x p q) (h₂ : Segment Γ N y q (b • q))
    (h₃ : Segment Γ N z q p) (h₄ : Segment Γ N w p (a • p)) :
    Drawn Γ (b * a) := by
  let j := (cycleDartEquiv N (r) c).symm ⟨x,hx⟩
  let k := nxt j
  let l := nxt k
  let m := nxt l
  have hj : edge j = x := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hk : edge k = y := by rw [show k = nxt j from rfl, cycleDartEquiv_next, hj, hxy]
  have hl : edge l = z := by rw [show l = nxt k from rfl, cycleDartEquiv_next, hk, hyz]
  have hm : edge m = w := by rw [show m = nxt l from rfl, cycleDartEquiv_next, hl, hzw]
  have hmj : nxt m = j := by
    apply (cycleDartEquiv N (r) c).injective
    apply Subtype.ext
    rw [cycleDartEquiv_next, hm, hwx, hj]
  let ω := wraps Γ N D c
  have hw : 0 + ω j + ω k + ω l + ω m = 1 := by
    have hr (i : idx) : (nxt i).val + 4 * ω i = i.val + 1 := wrap_eq Γ N D c hc i
    have hrm := hr m
    rw [hmj] at hrm
    have := hr j
    have hk' := hr k
    have hl' := hr l
    omega
  let f := NeighborhoodData.walkLoop N D (W₀)
  obtain ⟨F, d, hF, hd⟩ := FreeLoops.exists_deck_lift Γ f
  obtain ⟨g,hg⟩ : ∃ g : Γ, g • p = F (param j 0) := by
    apply (OrbitSurface.projection_eq_iff Γ _ _).mp
    obtain ⟨P,h₀,_,hP⟩ := h₁
    rw [← h₀, ← hP]
    refine Eq.trans ?_ (congrFun hF _).symm
    change _ = boundaryWalk N (r) ((W₀).map (param j 0))
    rw [cycleClosedLoop_segment, hj]
    rfl
  have hs := step Γ N D c F d hF hd
  have hj' := hs j hj h₁ 0 g (by rw [pow_zero,one_smul,hg])
  have hk' := hs k hk h₂ (0 + ω j) g hj'
  have hl' := hs l hl h₃ (0 + ω j + ω k) (g * b) (by rw [mul_smul]; exact hk')
  have hm' := hs m hm h₄ (0 + ω j + ω k + ω l) (g * b) hl'
  change (d ^ (0 + ω j + ω k + ω l + ω m)) • F (param (nxt m) 0) = _ at hm'
  rw [hw, pow_one, hmj, ← hg, ← mul_smul, ← mul_smul] at hm'
  have hprod : d * g = g * (b * a) := by
    rw [← mul_assoc]
    exact IsCancelSMul.right_cancel _ _ p hm'
  let front := NeighborhoodData.frontierLoop N D (W₀)
  obtain ⟨H⟩ := NeighborhoodData.frontier_homotopic_walk N D (W₀)
  obtain ⟨G,hG,hend⟩ := FreeLoops.exists_lift_of_freelyHomotopic Γ f front
    ⟨H.symm⟩ F hF d hd
  refine ⟨front, NeighborhoodData.frontierLoop_simple N D (W₀)
    (cycleClosedLoop_simple N (r) (C₀) c), ⟨fun t => g⁻¹ • G t,
      (isometry_smul ℍ ((g⁻¹ : Γ) : SL(2, ℝ))).continuous.comp G.continuous⟩, ?_, ?_⟩
  · funext t
    exact (OrbitSurface.projection_smul Γ g⁻¹ (G t)).trans (congrFun hG t)
  change g⁻¹ • G 1 = (b * a) • g⁻¹ • G 0
  have hh : g⁻¹ * d = b * a * g⁻¹ := by
    apply mul_right_cancel (b := g)
    rw [mul_assoc, hprod, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one]
  change G 1 = d • G 0 at hend
  rw [hend, ← mul_smul, hh, mul_smul]

end Walk

theorem rotation {X : Type*}
    (perm : Equiv.Perm (Fin 3 × Bool)) (start : Fin 3 × Bool → X)
    (hStart : ∀ d, start (perm d) = start d)
    (hCycle : ∀ d e, perm.SameCycle d e ↔ start d = start e)
    (x : Fin 3 × Bool) (j : Fin 3) (hNe : j ≠ x.1)
    (hFibre : ∀ d, start d = start x ↔ d = x ∨ d.1 = j) :
    ∃ b : Bool, perm x = (j,b) ∧ perm (j,!b) = x := by
  have hMove (d e : Fin 3 × Bool) (hne : d ≠ e) (he : start d = start e) :
      perm d ≠ d := by
    intro hFix
    obtain ⟨n,hn⟩ := (hCycle d e).mpr he
    exact hne ((Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hFix n).symm.trans hn)
  have hAlt : start (j,false) = start x := (hFibre _).mpr (Or.inr rfl)
  have hNoFix : perm x ≠ x :=
    hMove x (j,false) (fun he => hNe (congrArg Prod.fst he).symm) hAlt.symm
  have hv := ((hFibre (perm x)).mp (hStart x)).resolve_left hNoFix
  let b := (perm x).2
  have hb : perm x = (j,b) := Prod.ext hv rfl
  have hOpp : (j,!b) ≠ x := fun he => hNe (congrArg Prod.fst he)
  have hOppStart : start (j,!b) = start x := (hFibre _).mpr (Or.inr rfl)
  refine ⟨b,hb,?_⟩
  by_contra h
  have hf := ((hFibre (perm (j,!b))).mp ((hStart _).trans hOppStart)).resolve_left h
  let d := (perm (j,!b)).2
  have hd : perm (j,!b) = (j,d) := Prod.ext hf rfl
  have hChoices : d = b ∨ d = !b := by
    cases (show Bool from d) <;> cases (show Bool from b) <;> simp
  rcases hChoices with he | he
  · rw [he,←hb] at hd
    exact hOpp (perm.injective hd)
  · rw [he] at hd
    exact hMove (j,!b) x hOpp hOppStart hd

omit [IsCancelSMul Γ ℍ] in
theorem arm (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (x : NetworkDart N)
    (u : ℝ → ℍ) (hu : Isometry u) (a b : ℝ) (g : Γ)
    (h : ∀ t : I, dartPoint N (x,t) =
      OrbitSurface.projection Γ (u ((1 - (t : ℝ)) * a + (t : ℝ) * b))) :
    Segment Γ N x (g • u a) (g • u b) := by
  refine ⟨⟨fun t => g • u ((1 - (t : ℝ)) * a + (t : ℝ) * b), ?_⟩, ?_, ?_, ?_⟩
  · exact (isometry_smul ℍ (g : SL(2, ℝ))).continuous.comp
      (hu.continuous.comp (by fun_prop : Continuous
        (fun t : I => (1 - (t : ℝ)) * a + (t : ℝ) * b)))
  · change g • u ((1 - (0 : I).val) * a + (0 : I).val * b) = _
    simp
  · change g • u ((1 - (1 : I).val) * a + (1 : I).val * b) = _
    simp
  · exact fun t => (h t).trans (OrbitSurface.projection_smul Γ g _).symm

omit [IsCancelSMul Γ ℍ] in
theorem waist (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (x : N.Edge)
    (u : ℝ → ℍ) (hu : Isometry u) (L : ℝ) (e : Γ) (he : u L = e • u 0)
    (h₀ : N.start x = 0) (h₁ : N.finish x = L)
    (hv : N.curve x = OrbitSurface.projection Γ ∘ u) (b : Bool) :
    ∃ a : Γ, (a = e ∨ a = e⁻¹) ∧ Segment Γ N (x,b) (u 0) (a • u 0) := by
  cases b
  · refine ⟨e, Or.inl rfl, ?_⟩
    have hs := arm Γ N (x,false) u hu 0 L 1 (by
      intro t
      simp [dartPoint,dartParameter,h₀,h₁,hv])
    simpa only [one_smul, he] using hs
  · refine ⟨e⁻¹, Or.inr rfl, ?_⟩
    have hs := arm Γ N (x,true) u hu L 0 e⁻¹ (by
      intro t
      simp [dartPoint,dartParameter,h₀,h₁,hv])
    simpa only [he, inv_smul_smul] using hs

set_option maxHeartbeats 1700000 in
-- Keep both physical lifts through the construction of the embedded three-edge graph.
theorem connect (u v a : ℝ → ℍ) (hu : Isometry u) (hv : Isometry v) (ha : Isometry a)
    (L M ℓ : ℝ) (hL : 0 < L) (hM : 0 < M) (hℓ : 0 < ℓ)
    (A B : Γ) (hA : u L = A • u 0) (hB : v M = B • v 0)
    (huInj : InjOn (OrbitSurface.projection Γ ∘ u) (Ico 0 L))
    (hvInj : InjOn (OrbitSurface.projection Γ ∘ v) (Ico 0 M))
    (hDis : Disjoint (range (OrbitSurface.projection Γ ∘ u))
      (range (OrbitSurface.projection Γ ∘ v)))
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (hu₀ : u 0 = a 0) (hv₀ : v 0 = a ℓ)
    (hAway : Disjoint ((OrbitSurface.projection Γ ∘ a) '' Ioo 0 ℓ)
      (range (OrbitSurface.projection Γ ∘ u) ∪ range (OrbitSurface.projection Γ ∘ v))) :
    ∃ e f : Γ, (e = A ∨ e = A⁻¹) ∧ (f = B ∨ f = B⁻¹) ∧ Drawn Γ (f * e) := by
  let π := OrbitSurface.projection Γ
  let r := π ∘ a
  let p := π ∘ u
  let q := π ∘ v
  have hpL : p L = p 0 := (congrArg π hA).trans (OrbitSurface.projection_smul Γ _ _)
  have hqM : q M = q 0 := (congrArg π hB).trans (OrbitSurface.projection_smul Γ _ _)
  have hu0 : p 0 = r 0 := congrArg π hu₀
  have hv0 : q 0 = r ℓ := congrArg π hv₀
  have hRange : Disjoint (range p) (range q) := hDis
  have hArcAway : Disjoint (r '' Ioo 0 ℓ) (range p ∪ range q) := hAway
  let N : EmbeddedNetwork.{0,0} (OrbitSurface Γ) :=
    { vertices := {p 0,q 0}
      Edge := Fin 3
      start := ![0,0,0]
      finish := ![L,M,ℓ]
      curve := ![p,q,r]
      interval_pos := by
        intro e
        fin_cases e <;> first | exact hL | exact hM | exact hℓ
      lipschitz := by
        intro e
        fin_cases e <;> first
          | exact projected_geodesic_lipschitz Γ u hu
          | exact projected_geodesic_lipschitz Γ v hv
          | exact projected_geodesic_lipschitz Γ a ha
      start_vertex := by
        intro e
        fin_cases e
        · change p 0 ∈ ({p 0,q 0} : Finset _)
          simp
        · change q 0 ∈ ({p 0,q 0} : Finset _)
          simp
        · change r 0 ∈ ({p 0,q 0} : Finset _)
          exact Finset.mem_insert.mpr (Or.inl hu0.symm)
      finish_vertex := by
        intro e
        fin_cases e
        · change p L ∈ ({p 0,q 0} : Finset _)
          rw [hpL]
          simp
        · change q M ∈ ({p 0,q 0} : Finset _)
          rw [hqM]
          simp
        · change r ℓ ∈ ({p 0,q 0} : Finset _)
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hv0.symm))
      interval_injective := by
        intro e
        fin_cases e
        · exact huInj
        · exact hvInj
        · change InjOn r (Ico 0 ℓ)
          intro s hs t ht he
          exact hArc ⟨hs.1,hs.2.le⟩ ⟨ht.1,ht.2.le⟩ he
      interior_avoids := by
        intro e
        fin_cases e
        · apply Set.disjoint_left.mpr
          rintro _ ⟨t,ht,rfl⟩ he
          change p t ∈ ({p 0,q 0} : Finset _) at he
          simp only [Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with he | he
          · exact (ne_of_gt ht.1) (huInj ⟨ht.1.le,ht.2⟩ ⟨le_rfl,hL⟩ he)
          · exact Set.disjoint_left.mp hRange (mem_range_self t) ⟨0,he.symm⟩
        · apply Set.disjoint_left.mpr
          rintro _ ⟨t,ht,rfl⟩ he
          change q t ∈ ({p 0,q 0} : Finset _) at he
          simp only [Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with he | he
          · exact Set.disjoint_left.mp hRange ⟨0,he.symm⟩ (mem_range_self t)
          · exact (ne_of_gt ht.1) (hvInj ⟨ht.1.le,ht.2⟩ ⟨le_rfl,hM⟩ he)
        · apply hArcAway.mono_right
          intro t ht
          change t ∈ ({p 0,q 0} : Finset _) at ht
          simp only [Finset.mem_insert,Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact Or.inl (mem_range_self _)
          · exact Or.inr (mem_range_self _)
      interiors_disjoint := by
        intro e f hef
        have hP : Disjoint (r '' Ioo 0 ℓ) (p '' Ioo 0 L) :=
          hArcAway.mono_right ((image_subset_range _ _).trans subset_union_left)
        have hQ : Disjoint (r '' Ioo 0 ℓ) (q '' Ioo 0 M) :=
          hArcAway.mono_right ((image_subset_range _ _).trans subset_union_right)
        have hPQ : Disjoint (p '' Ioo 0 L) (q '' Ioo 0 M) :=
          hRange.mono (image_subset_range _ _) (image_subset_range _ _)
        fin_cases e <;> fin_cases f <;> first
          | exact (hef rfl).elim
          | exact hP
          | exact hP.symm
          | exact hQ
          | exact hQ.symm
          | exact hPQ
          | exact hPQ.symm
      vertices_covered := by
        intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩ }
  have hGeo : ProjectedGeodesicEdges Γ N := by
    intro e
    fin_cases e <;> first
      | exact ⟨u,hu,fun _ => rfl⟩
      | exact ⟨v,hv,fun _ => rfl⟩
      | exact ⟨a,ha,fun _ => rfl⟩
  obtain ⟨D,_,_⟩ := WP.V5.Stage1.SupportRelativeClassical.collared_small_regular_neighborhood
    Γ N hGeo Set.univ isOpen_univ (subset_univ _)
  let S : Fin 3 × Bool → OrbitSurface Γ := dartStart N
  let perm : Equiv.Perm (Fin 3 × Bool) := D.rotation.successor
  let q₀ : Fin 3 × Bool := (2,true)
  let p₀ : Fin 3 × Bool := (2,false)
  have hpq : p 0 ≠ q 0 := fun he =>
    Set.disjoint_left.mp hRange (mem_range_self 0) ⟨0,he.symm⟩
  have hp : S p₀ = p 0 := hu0.symm
  have hq : S q₀ = q 0 := hv0.symm
  have hpLoop (b : Bool) : S (0,b) = p 0 := by
    cases b
    · rfl
    · exact hpL
  have hqLoop (b : Bool) : S (1,b) = q 0 := by
    cases b
    · rfl
    · exact hqM
  have hpFibre (e : Fin 3 × Bool) : S e = S p₀ ↔ e = p₀ ∨ e.1 = 0 := by
    obtain ⟨j,b⟩ := e
    fin_cases j
    · change S (0,b) = S p₀ ↔ (0,b) = p₀ ∨ (0 : Fin 3) = 0
      rw [hpLoop,hp]
      simp
    · change S (1,b) = S p₀ ↔ (1,b) = p₀ ∨ (1 : Fin 3) = 0
      rw [hqLoop,hp]
      simp [p₀,Ne.symm hpq]
    · cases b
      · change S p₀ = S p₀ ↔ p₀ = p₀ ∨ p₀.1 = 0
        simp
      · change S q₀ = S p₀ ↔ q₀ = p₀ ∨ q₀.1 = 0
        rw [hq,hp]
        simp [p₀,q₀,Ne.symm hpq]
  have hqFibre (e : Fin 3 × Bool) : S e = S q₀ ↔ e = q₀ ∨ e.1 = 1 := by
    obtain ⟨j,b⟩ := e
    fin_cases j
    · change S (0,b) = S q₀ ↔ (0,b) = q₀ ∨ (0 : Fin 3) = 1
      rw [hpLoop,hq]
      simp [q₀,hpq]
    · change S (1,b) = S q₀ ↔ (1,b) = q₀ ∨ (1 : Fin 3) = 1
      rw [hqLoop,hq]
      simp
    · cases b
      · change S p₀ = S q₀ ↔ p₀ = q₀ ∨ p₀.1 = 1
        rw [hp,hq]
        simp [p₀,q₀,hpq]
      · change S q₀ = S q₀ ↔ q₀ = q₀ ∨ q₀.1 = 1
        simp
  obtain ⟨m,hm₁,hm₂⟩ := rotation perm S D.rotation.start_eq D.rotation.vertex_cycles
    q₀ 1 (by decide) hqFibre
  obtain ⟨n,hn₁,hn₂⟩ := rotation perm S D.rotation.start_eq D.rotation.vertex_cycles
    p₀ 0 (by decide) hpFibre
  let x : NetworkDart N := p₀
  let y : NetworkDart N := (1,m)
  let z : NetworkDart N := q₀
  let w : NetworkDart N := (0,n)
  have hxy : D.rotation.face N x = y := hm₁
  have hyz : D.rotation.face N y = z := hm₂
  have hzw : D.rotation.face N z = w := hn₁
  let c := D.rotation.dartCycle N x
  have hY : D.rotation.dartCycle N y = c := hxy ▸ dartCycle_face N D.rotation x
  have hZ : D.rotation.dartCycle N z = c :=
    (hyz ▸ dartCycle_face N D.rotation y).trans hY
  have hW : D.rotation.dartCycle N w = c :=
    (hzw ▸ dartCycle_face N D.rotation z).trans hZ
  have hAll : ({x,y,z,w} : Finset (NetworkDart N)) ⊆ D.rotation.cycleDarts N c := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    apply (D.rotation.mem_cycleDarts N _ _).mpr
    rcases ht with rfl | rfl | rfl | rfl
    · rfl
    · exact hY
    · exact hZ
    · exact hW
  have hFour : ({x,y,z,w} : Finset (NetworkDart N)).card = 4 := by
    have hxy : x ≠ y := by
      change ((2,false) : Fin 3 × Bool) ≠ (1,m)
      exact fun h => (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.fst h)
    have hxz : x ≠ z := by
      change ((2,false) : Fin 3 × Bool) ≠ (2,true)
      decide
    have hxw : x ≠ w := by
      change ((2,false) : Fin 3 × Bool) ≠ (0,n)
      exact fun h => (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst h)
    have hyz' : y ≠ z := by
      change ((1,m) : Fin 3 × Bool) ≠ (2,true)
      exact fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst h)
    have hyw : y ≠ w := by
      change ((1,m) : Fin 3 × Bool) ≠ (0,n)
      exact fun h => (by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.fst h)
    have hzw' : z ≠ w := by
      change ((2,true) : Fin 3 × Bool) ≠ (0,n)
      exact fun h => (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst h)
    rw [Finset.card_insert_of_notMem (show x ∉ ({y,z,w} : Finset (NetworkDart N)) by
          simp [hxy,hxz,hxw]),
      Finset.card_insert_of_notMem (show y ∉ ({z,w} : Finset (NetworkDart N)) by simp [hyz',hyw]),
      Finset.card_insert_of_notMem (show z ∉ ({w} : Finset (NetworkDart N)) by simp [hzw']),
      Finset.card_singleton]
  have hwx : D.rotation.face N w = x := hn₂
  have hmx : x ∈ D.rotation.cycleDarts N c :=
    (D.rotation.mem_cycleDarts N c _).mpr rfl
  have hsize : (D.rotation.cycleDarts N c).card = 4 := by
    have h₄ : ((D.rotation.face N) ^ 4) x = ((D.rotation.face N) ^ 0) x := by
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, pow_succ',
        Equiv.Perm.mul_apply, pow_one, hxy, hyz, hzw, hwx, pow_zero, Equiv.Perm.one_apply]
    have hmod : Nat.ModEq (D.rotation.cycleDarts N c).card 4 0 :=
      ((face_isCycleOn N D.rotation c).pow_apply_eq_pow_apply hmx).mp h₄
    exact le_antisymm (Nat.le_of_dvd (by decide) (Nat.modEq_zero_iff_dvd.mp hmod))
      (hFour ▸ Finset.card_le_card hAll)
  obtain ⟨e,he,he'⟩ := waist Γ N 0 u hu L A hA rfl rfl rfl n
  obtain ⟨f,hf,hf'⟩ := waist Γ N 1 v hv M B hB rfl rfl rfl m
  refine ⟨e,f,he,hf,four Γ N D c hsize hmx hxy hyz hzw hwx _ _ e f ?_ hf' ?_ he'⟩
  · simpa only [one_smul, hu₀, hv₀] using arm Γ N x a ha 0 ℓ 1 (fun _ => rfl)
  · simpa only [one_smul, hu₀, hv₀] using arm Γ N z a ha ℓ 0 1 (fun _ => rfl)

end WP.V5.GenuineChildCut.TightBridge
end
