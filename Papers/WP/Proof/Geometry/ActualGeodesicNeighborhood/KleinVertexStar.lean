import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.Specification
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

/-! Ambient local star charts for the original finite projected geodesic
network. Compact portions of edges away from a vertex are excluded before
all incident edges are moved to one common original covering sheet. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Function
open scoped UpperHalfPlane MatrixGroups
universe u v

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel

/-- In the original ambient topology, a sufficiently small neighborhood of
an actual vertex meets only the prescribed short initial or final edge parts. -/
theorem exists_open_vertex_star {X : Type u} [MetricSpace X]
    (N : EmbeddedNetwork.{u, v} X) (p : X) (hp : p ∈ N.vertices)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      ∀ x ∈ V ∩ N.support, ∃ (e : N.Edge) (t : ℝ),
        t ∈ Icc (N.start e) (N.finish e) ∧ N.curve e t = x ∧
        ((N.curve e (N.start e) = p ∧ t < N.start e + ε) ∨
         (N.curve e (N.finish e) = p ∧ N.finish e - ε < t)) := by
  classical
  let A (e : N.Edge) : Set ℝ :=
    (if N.curve e (N.start e) = p then Ici (N.start e + ε) else univ)
  let B (e : N.Edge) : Set ℝ :=
    (if N.curve e (N.finish e) = p then Iic (N.finish e - ε) else univ)
  let P (e : N.Edge) := Icc (N.start e) (N.finish e) ∩ (A e ∩ B e)
  let K := ⋃ e : N.Edge, N.curve e '' P e
  have hK : IsCompact K := by
    apply isCompact_iUnion
    intro e
    have hA : IsClosed (A e) := by dsimp only [A]; split_ifs; exacts [isClosed_Ici,isClosed_univ]
    have hB : IsClosed (B e) := by dsimp only [B]; split_ifs; exacts [isClosed_Iic,isClosed_univ]
    exact (isCompact_Icc.inter_right (hA.inter hB)).image (N.lipschitz e).continuous
  have hpK : p ∉ K := by
    rintro h
    obtain ⟨e,t,ht,he⟩ := mem_iUnion.mp h
    have hte : t ∈ Icc (N.start e) (N.finish e) := ht.1
    rcases eq_or_lt_of_le hte.1 with h | h
    · have hStart : N.curve e (N.start e) = p := h ▸ he
      have hh := ht.2.1
      dsimp only [A] at hh
      rw [ite_eq_left hStart] at hh
      have hcontra : N.start e + ε ≤ t := hh
      linarith only [h,hcontra,hε]
    · rcases eq_or_lt_of_le hte.2 with h' | h'
      · have hFinish : N.curve e (N.finish e) = p := h' ▸ he
        have hh := ht.2.2
        dsimp only [B] at hh
        rw [ite_eq_left hFinish] at hh
        have hcontra : t ≤ N.finish e - ε := hh
        linarith only [h',hcontra,hε]
      · exact Set.disjoint_left.mp (N.interior_avoids e) ⟨t,⟨h,h'⟩,he⟩ hp
  refine ⟨Kᶜ,hK.isClosed.isOpen_compl,hpK,?_⟩
  intro x hx
  obtain ⟨e,t,ht,he⟩ := mem_iUnion.mp hx.2
  refine ⟨e,t,ht,he,?_⟩
  by_contra! hn
  have hA : t ∈ A e := by
    dsimp only [A]
    split_ifs with h
    · exact (hn.1 h)
    · exact mem_univ _
  have hB : t ∈ B e := by
    dsimp only [B]
    split_ifs with h
    · exact (hn.2 h)
    · exact mem_univ _
  exact hx.1 (mem_iUnion.mpr ⟨e,t,⟨ht,hA,hB⟩,he⟩)

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.FiniteCut

/-- Every genuine unit-speed hyperbolic edge interval is exactly a real
straight chord in the original Klein chart. Both inclusions retain the
literal interval, including reversed parameter order. -/
theorem klein_image_isometric_interval (axis : ℝ → ℍ) (haxis : Isometry axis) (s t : ℝ) :
    klein '' (axis '' uIcc s t) = segment ℝ (klein (axis s)) (klein (axis t)) := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨r,hr,rfl⟩,rfl⟩
    apply metric_between_mem_klein_segment
    rw [haxis.dist_eq,haxis.dist_eq,haxis.dist_eq]
    exact dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp (by simpa [segment_eq_uIcc] using hr))
  · intro y hy
    let A := klein (axis s)
    let B := klein (axis t)
    rcases eq_or_ne s t with rfl | hst
    · rw [segment_same] at hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact mem_image_of_mem _ (mem_image_of_mem _ left_mem_uIcc)
    · have hAB : B ≠ A := fun h => hst (haxis.injective (klein_injective h)).symm
      let F : ℝ → ℝ := fun r => dist A (klein (axis r))
      have hF : Continuous F := continuous_const.dist (continuous_klein.comp haxis.continuous)
      have hcoeff (z : ℂ) (hz : z ∈ segment ℝ A B) :
          ∃ r ∈ Icc (0 : ℝ) 1, z = A + r • (B - A) ∧ dist A z = r * ‖B - A‖ := by
        obtain ⟨c,r,hc,hr,hcr,he⟩ := hz
        have hEq : z = A + r • (B - A) := by
          have hc' : c = 1 - r := by linarith only [hcr]
          rw [←he,hc',sub_smul,one_smul,smul_sub]
          abel
        refine ⟨r,⟨hr,by linarith only [hc,hcr]⟩,hEq,?_⟩
        rw [hEq,dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
      obtain ⟨r,hr,hey,hyDist⟩ := hcoeff y hy
      have hRange : dist A y ∈ uIcc (F s) (F t) := by
        have hFs : F s = 0 := dist_self _
        have hFt : F t = ‖B - A‖ := dist_comm A B |>.trans (dist_eq_norm B A)
        rw [hFs,hFt,uIcc_of_le (norm_nonneg _),hyDist]
        exact ⟨mul_nonneg hr.1 (norm_nonneg _),mul_le_of_le_one_left (norm_nonneg _) hr.2⟩
      obtain ⟨u,hu,huEq⟩ := intermediate_value_uIcc hF.continuousOn hRange
      have huSeg : klein (axis u) ∈ segment ℝ A B := by
        apply metric_between_mem_klein_segment
        rw [haxis.dist_eq,haxis.dist_eq,haxis.dist_eq]
        exact dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp (by simpa [segment_eq_uIcc] using hu))
      obtain ⟨r',_,he',hd'⟩ := hcoeff (klein (axis u)) huSeg
      have hEq : r' = r := mul_right_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB))
        (hd'.symm.trans (huEq.trans hyDist))
      rw [hEq] at he'
      exact ⟨axis u,mem_image_of_mem _ hu,he'.trans hey.symm⟩

/-- Physical arclength from the starting endpoint of an oriented original dart. -/
def dartTravel {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u, v} X)
    (d : NetworkDart N) (t : ℝ) : ℝ :=
  if d.2 then N.finish d.1 - t else N.start d.1 + t

private theorem isometry_dartTravel {X : Type u} [MetricSpace X]
    (N : EmbeddedNetwork.{u, v} X) (d : NetworkDart N) : Isometry (dartTravel N d) := by
  apply isometry_iff_dist_eq.mpr
  intro s t
  simp only [dartTravel,Real.dist_eq]
  split_ifs
  · rw [show N.finish d.1 - s - (N.finish d.1 - t) = t - s by ring,abs_sub_comm]
  · rw [show N.start d.1 + s - (N.start d.1 + t) = s - t by ring]

/-- A complete oriented geodesic lift of each incident original dart can be
placed at one chosen representative of the actual vertex. -/
theorem exists_incident_dart_lift {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N)
    (d : NetworkDart N) (z : ℍ) (hz : dartStart N d = OrbitSurface.projection Γ z) :
    ∃ b : ℝ → ℍ, Isometry b ∧ b 0 = z ∧
      ∀ t, OrbitSurface.projection Γ (b t) = N.curve d.1 (dartTravel N d t) := by
  obtain ⟨c,hc,hcProj⟩ := hN d.1
  have hStart : N.curve d.1 (dartTravel N d 0) = dartStart N d := by
    simp [dartTravel,dartStart]
  have he : OrbitSurface.projection Γ (c (dartTravel N d 0)) = OrbitSurface.projection Γ z :=
    (hcProj _).symm.trans (hStart.trans hz)
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  let b : ℝ → ℍ := fun t => γ • c (dartTravel N d t)
  exact ⟨b,(OrbitSurface.isometry_action Γ γ).comp (hc.comp (isometry_dartTravel N d)),hγ,fun t =>
    (OrbitSurface.projection_smul Γ γ _).trans (hcProj _).symm⟩

/-- In a common injective sheet the actual graph germ is exactly the union
of the short radial lifts of its incident darts, with both sides of an
original loop kept separate. -/
theorem exists_actual_vertex_sheet {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N)
    (p : OrbitSurface Γ) (hp : p ∈ N.vertices) (z : ℍ)
    (hz : OrbitSurface.projection Γ z = p) :
    ∃ (r δ : ℝ), 0 < r ∧ 0 < δ ∧
      (∀ e, δ ≤ (N.finish e - N.start e) / 2) ∧
      InjOn (OrbitSurface.projection Γ) (ball z r) ∧
      ∃ b : {d : NetworkDart N // dartStart N d = p} → ℝ → ℍ,
        (∀ d, Isometry (b d) ∧ b d 0 = z ∧
          ∀ t, OrbitSurface.projection Γ (b d t) = N.curve d.val.1 (dartTravel N d.val t)) ∧
        (OrbitSurface.projection Γ ⁻¹' N.support) ∩ ball z r =
          (⋃ d, b d '' Icc 0 δ) ∩ ball z r := by
  obtain ⟨ρ,hρ,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  have hEdges : (Finset.univ : Finset N.Edge).Nonempty := by
    obtain ⟨e,_⟩ := N.vertices_covered p hp
    exact ⟨e,Finset.mem_univ _⟩
  let δ := min (ρ / 2) (Finset.univ.inf' hEdges (fun e => (N.finish e - N.start e) / 2))
  have hδ : 0 < δ := by
    apply lt_min (by positivity)
    rw [Finset.lt_inf'_iff]
    intro e _
    exact half_pos (sub_pos.mpr (N.interval_pos e))
  have hδρ : δ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hδHalf (e : N.Edge) : δ ≤ (N.finish e - N.start e) / 2 :=
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ e))
  have hδe (e : N.Edge) : δ ≤ N.finish e - N.start e :=
    (hδHalf e).trans (half_lt_self (sub_pos.mpr (N.interval_pos e))).le
  obtain ⟨V,hV,hpV,hstar⟩ := exists_open_vertex_star N p hp δ hδ
  have hopen : IsOpen (OrbitSurface.projection Γ ⁻¹' V) :=
    hV.preimage (OrbitSurface.continuous_projection Γ)
  have hzV : z ∈ OrbitSurface.projection Γ ⁻¹' V := by
    change OrbitSurface.projection Γ z ∈ V
    rwa [hz]
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hzV)
  let r := min ρ s
  have hr : 0 < r := lt_min hρ hs
  have hrρ : ball z r ⊆ ball z ρ := ball_subset_ball (min_le_left _ _)
  have hrV : ball z r ⊆ OrbitSurface.projection Γ ⁻¹' V :=
    (ball_subset_ball (min_le_right _ _)).trans hsub
  have hExist (d : {d : NetworkDart N // dartStart N d = p}) :=
    exists_incident_dart_lift N hN d.val z (d.property.trans hz.symm)
  choose b hb hb0 hbProj using hExist
  have hLiftMem (d : {d : NetworkDart N // dartStart N d = p}) {t : ℝ}
      (ht : t ∈ Icc 0 δ) : b d t ∈ ball z ρ := by
    rw [mem_ball,←hb0 d,(hb d).dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt hδρ
  have hInj : InjOn (OrbitSurface.projection Γ) (ball z ρ) := by
    intro x hx y hy he
    have he' : (fun q : ball z ρ => OrbitSurface.projection Γ q.val) ⟨x,hx⟩ =
        (fun q : ball z ρ => OrbitSurface.projection Γ q.val) ⟨y,hy⟩ := he
    exact congrArg Subtype.val (hIso.injective he')
  refine ⟨r,δ,hr,hδ,hδHalf,hInj.mono hrρ,b,fun d => ⟨hb d,hb0 d,hbProj d⟩,?_⟩
  ext w
  constructor
  · rintro ⟨hw,hwr⟩
    obtain ⟨e,t,ht,he,hend⟩ := hstar _ ⟨hrV hwr,hw⟩
    have hHit (d : {d : NetworkDart N // dartStart N d = p}) {u : ℝ}
        (hu : u ∈ Icc 0 δ) (heq : N.curve d.val.1 (dartTravel N d.val u) = N.curve e t) :
        w ∈ ⋃ d, b d '' Icc 0 δ := by
      refine mem_iUnion.mpr ⟨d,u,hu,?_⟩
      exact hInj (hLiftMem d hu) (hrρ hwr) ((hbProj d u).trans (heq.trans he))
    refine ⟨?_,hwr⟩
    rcases hend with ⟨he₀,ht₀⟩ | ⟨he₁,ht₁⟩
    · let d : {d : NetworkDart N // dartStart N d = p} :=
        ⟨(e,false),by simpa [dartStart] using he₀⟩
      apply hHit d (u := t - N.start e)
      · exact ⟨sub_nonneg.mpr ht.1,by linarith only [ht₀]⟩
      · change N.curve e (N.start e + (t - N.start e)) = N.curve e t
        congr 1
        ring
    · let d : {d : NetworkDart N // dartStart N d = p} :=
        ⟨(e,true),by simpa [dartStart] using he₁⟩
      apply hHit d (u := N.finish e - t)
      · exact ⟨sub_nonneg.mpr ht.2,by linarith only [ht₁]⟩
      · change N.curve e (N.finish e - (N.finish e - t)) = N.curve e t
        congr 1
        ring
  · rintro ⟨hw,hwr⟩
    obtain ⟨d,t,ht,rfl⟩ := mem_iUnion.mp hw
    refine ⟨?_,hwr⟩
    change OrbitSurface.projection Γ (b d t) ∈ N.support
    rw [hbProj d]
    refine mem_iUnion.mpr ⟨d.val.1,dartTravel N d.val t,?_,rfl⟩
    have hf := ht.2.trans (hδe d.val.1)
    simp only [dartTravel]
    split_ifs <;> constructor <;> linarith only [hf,ht.1]

/-- Short positive initial pieces of distinct oriented darts are disjoint,
including opposite darts of a loop at the same quotient point. -/
theorem eq_dart_of_short_interior_eq {X : Type u} [MetricSpace X]
    (N : EmbeddedNetwork.{u, v} X) (d e : NetworkDart N) (s t : ℝ)
    (hs₀ : 0 < s) (ht₀ : 0 < t)
    (hs : s < (N.finish d.1 - N.start d.1) / 2)
    (ht : t < (N.finish e.1 - N.start e.1) / 2)
    (he : N.curve d.1 (dartTravel N d s) = N.curve e.1 (dartTravel N e t)) : d = e := by
  have inside (f : NetworkDart N) (r : ℝ) (hr₀ : 0 < r)
      (hr : r < (N.finish f.1 - N.start f.1) / 2) :
      dartTravel N f r ∈ Ioo (N.start f.1) (N.finish f.1) := by
    simp only [dartTravel]
    split_ifs <;> constructor <;> linarith only [hr₀,hr]
  have hds := inside d s hs₀ hs
  have het := inside e t ht₀ ht
  have hEdge : d.1 = e.1 := by
    by_contra hne
    exact Set.disjoint_left.mp (N.interiors_disjoint d.1 e.1 hne)
      (mem_image_of_mem _ hds) ⟨_,het,he.symm⟩
  obtain ⟨d,b⟩ := d
  obtain ⟨e,c⟩ := e
  change d = e at hEdge
  subst e
  have hParam := N.interval_injective d ⟨hds.1.le,hds.2⟩ ⟨het.1.le,het.2⟩ he
  change s < (N.finish d - N.start d) / 2 at hs
  change t < (N.finish d - N.start d) / 2 at ht
  cases b <;> cases c <;> try rfl
  · simp only [dartTravel, Bool.false_eq_true, ↓reduceIte] at hParam
    exfalso
    linarith only [hs,ht,hParam]
  · simp only [dartTravel, Bool.false_eq_true, ↓reduceIte] at hParam
    exfalso
    linarith only [hs,ht,hParam]

/-- The original projected geodesic graph has a straight radial star in an
actual Klein sheet at every vertex. Its distinct half-edges have distinct
unit directions, including loops at the vertex. -/
theorem exists_actual_vertex_klein_star_with_parametrizations {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N)
    (p : OrbitSurface Γ) (hp : p ∈ N.vertices) (z : ℍ)
    (hz : OrbitSurface.projection Γ z = p) :
    ∃ r : ℝ, 0 < r ∧ InjOn (OrbitSurface.projection Γ) (ball z r) ∧
      ∃ (endpoint : {d : NetworkDart N // dartStart N d = p} → ℂ),
        (∀ d, endpoint d ≠ klein z) ∧
        Injective (fun d => ‖endpoint d - klein z‖⁻¹ • (endpoint d - klein z)) ∧
        klein '' ((OrbitSurface.projection Γ ⁻¹' N.support) ∩ ball z r) =
          (⋃ d, segment ℝ (klein z) (endpoint d)) ∩ (klein '' ball z r) ∧
        ∃ (δ : ℝ) (b : {d : NetworkDart N // dartStart N d = p} → ℝ → ℍ),
          0 < δ ∧ r ≤ δ ∧ (∀ e, δ ≤ (N.finish e - N.start e) / 2) ∧
          ∀ d, Isometry (b d) ∧ b d 0 = z ∧ endpoint d = klein (b d δ) ∧
            ∀ t, OrbitSurface.projection Γ (b d t) = N.curve d.val.1 (dartTravel N d.val t) := by
  obtain ⟨r,δ,hr,hδ,hHalf,hInj,b,hb,hStar⟩ := exists_actual_vertex_sheet N hN p hp z hz
  let R := min r (δ / 2)
  let D := {d : NetworkDart N // dartStart N d = p}
  let E (d : D) := klein (b d (δ / 2))
  have hR : 0 < R := lt_min hr (half_pos hδ)
  have hSub : ball z R ⊆ ball z r := ball_subset_ball (min_le_left _ _)
  have hB₀ (d : D) (t : ℝ) : dist (b d t) z = |t| := by
    rw [←(hb d).2.1,(hb d).1.dist_eq,Real.dist_eq,sub_zero]
  have hE (d : D) : E d ≠ klein z := by
    intro he
    have h := (hb d).1.injective ((klein_injective he).trans (hb d).2.1.symm)
    exact (half_pos hδ).ne' h
  have hI (d : D) : klein '' (b d '' Icc 0 (δ / 2)) = segment ℝ (klein z) (E d) := by
    have h := klein_image_isometric_interval (b d) (hb d).1 0 (δ / 2)
    rw [uIcc_of_le (half_pos hδ).le,(hb d).2.1] at h
    exact h
  have hShort : (OrbitSurface.projection Γ ⁻¹' N.support) ∩ ball z R =
      (⋃ d, b d '' Icc 0 (δ / 2)) ∩ ball z R := by
    ext w
    constructor
    · rintro ⟨hw,hwR⟩
      have ⟨hHit,_⟩ := (Set.ext_iff.mp hStar w).mp ⟨hw,hSub hwR⟩
      obtain ⟨d,t,ht,rfl⟩ := mem_iUnion.mp hHit
      refine ⟨mem_iUnion.mpr ⟨d,t,⟨ht.1,?_⟩,rfl⟩,hwR⟩
      have hw := mem_ball.mp hwR
      rw [hB₀,abs_of_nonneg ht.1] at hw
      exact hw.le.trans (min_le_right _ _)
    · rintro ⟨hw,hwR⟩
      obtain ⟨d,t,ht,rfl⟩ := mem_iUnion.mp hw
      have h : (b d t) ∈ (⋃ d, b d '' Icc 0 δ) ∩ ball z r :=
        ⟨mem_iUnion.mpr ⟨d,t,⟨ht.1,ht.2.trans (half_lt_self hδ).le⟩,rfl⟩,hSub hwR⟩
      exact ⟨((Set.ext_iff.mp hStar _).mpr h).1,hwR⟩
  refine ⟨R,hR,hInj.mono hSub,E,hE,?_,?_,?_⟩
  · intro d e heq
    let A := klein z
    let L (c : D) : ℝ := ‖E c - A‖
    have hL (c : D) : 0 < L c := norm_pos_iff.mpr (sub_ne_zero.mpr (hE c))
    let u := min (L d) (L e) / 2
    have hu : 0 < u := half_pos (lt_min (hL d) (hL e))
    have hud : u < L d := (half_lt_self (lt_min (hL d) (hL e))).trans_le (min_le_left _ _)
    have hue : u < L e := (half_lt_self (lt_min (hL d) (hL e))).trans_le (min_le_right _ _)
    let ray (c : D) := A + u • ((L c)⁻¹ • (E c - A))
    have hRay (c : D) (huc : u < L c) : ray c ∈ segment ℝ A (E c) := by
      let v := u / L c
      have hv₀ : 0 ≤ v := (div_pos hu (hL c)).le
      have hv₁ : v ≤ 1 := (div_le_one (hL c)).mpr huc.le
      have he : ray c = A + v • (E c - A) := by
        change A + u • ((L c)⁻¹ • (E c - A)) = A + (u / L c) • (E c - A)
        rw [smul_smul,div_eq_mul_inv]
      refine ⟨1-v,v,sub_nonneg.mpr hv₁,hv₀,by ring,?_⟩
      rw [he,sub_smul,one_smul,smul_sub]
      abel
    have hy : ray d = ray e := congrArg (fun q : ℂ => A + u • q) heq
    have hAway (c : D) : ray c ≠ A := by
      intro h
      have hs : u • ((L c)⁻¹ • (E c - A)) = 0 := add_right_injective A (h.trans (add_zero A).symm)
      exact (smul_ne_zero hu.ne' (smul_ne_zero (inv_ne_zero (hL c).ne')
        (sub_ne_zero.mpr (hE c)))) hs
    obtain ⟨_,⟨s,hs,rfl⟩,hps⟩ := (hI d).symm.subset (hRay d hud)
    obtain ⟨_,⟨t,ht,rfl⟩,hpt⟩ := (hI e).symm.subset (hRay e hue)
    have hPos (c : D) (v : ℝ) (hv : 0 ≤ v) (he : klein (b c v) = ray c) : 0 < v := by
      rcases eq_or_lt_of_le hv with hm | hm
      · exact False.elim (hAway c (he.symm.trans (congrArg klein
          ((congrArg (b c) hm.symm).trans (hb c).2.1))))
      · exact hm
    have hLt (c : D) (v : ℝ) (hv : v ≤ δ / 2) : v < (N.finish c.val.1 - N.start c.val.1)/2 :=
      (hv.trans_lt (half_lt_self hδ)).trans_le (hHalf c.val.1)
    have heW := klein_injective (hps.trans (hy.trans hpt.symm))
    have heP := congrArg (OrbitSurface.projection Γ) heW
    rw [(hb d).2.2,(hb e).2.2] at heP
    exact Subtype.ext (eq_dart_of_short_interior_eq N d.val e.val s t
      (hPos d s hs.1 hps) (hPos e t ht.1 hpt) (hLt d s hs.2) (hLt e t ht.2) heP)
  · rw [hShort, image_inter klein_injective, image_iUnion]
    congr 1
    exact iUnion_congr hI

  · refine ⟨δ / 2,b,half_pos hδ,min_le_right _ _,?_,?_⟩
    · exact fun e => (half_lt_self hδ).le.trans (hHalf e)
    · exact fun d => ⟨(hb d).1,(hb d).2.1,rfl,(hb d).2.2⟩

/-- The original Klein star, forgetting its per-dart parameter data. -/
theorem exists_actual_vertex_klein_star {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N)
    (p : OrbitSurface Γ) (hp : p ∈ N.vertices) (z : ℍ)
    (hz : OrbitSurface.projection Γ z = p) :
    ∃ r : ℝ, 0 < r ∧ InjOn (OrbitSurface.projection Γ) (ball z r) ∧
      ∃ (endpoint : {d : NetworkDart N // dartStart N d = p} → ℂ),
        (∀ d, endpoint d ≠ klein z) ∧
        Injective (fun d => ‖endpoint d - klein z‖⁻¹ • (endpoint d - klein z)) ∧
        klein '' ((OrbitSurface.projection Γ ⁻¹' N.support) ∩ ball z r) =
          (⋃ d, segment ℝ (klein z) (endpoint d)) ∩ (klein '' ball z r) := by
  obtain ⟨r,hr,hInj,endpoint,hEnd,hDistinct,hStar,_⟩ :=
    exists_actual_vertex_klein_star_with_parametrizations N hN p hp z hz
  exact ⟨r,hr,hInj,endpoint,hEnd,hDistinct,hStar⟩

end WP.V5.Stage1.GeodesicNeighborhood
