import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.OriginalVertexRailOccurrences

/-! The original marked vertex rails give the full local quotient
separation and arbitrary radial coverage required by the actual
collared regular neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology Metric
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ}
variable {C : ActualNetworkVertexRails N R angle} (G : ActualNetworkEdgeRails C)
variable (ε : ℝ) (hε : 0 < ε)
variable (hWidth : ∀ (d : NetworkDart N) (s : I) (r : ℝ), |r| < ε →
  ‖originalLiftedDartRail G d (s.val,r)‖ < 1)

set_option maxHeartbeats 500000 in
/-- The original finite vertex star has exact local strip fibers and
arbitrary radial coverage for the same globally projected dart rails. -/
theorem projectedNetworkDartRail_vertex_support (p : OrbitSurface Γ) (hp : p ∈ N.vertices) :
    let F := projectedNetworkDartRail G ε hε hWidth
    LocalDartRibbonAt N R F p ∧ DartRibbonCoversAt N F p := by
  let K := C p hp
  let J := Fin K.n × Bool
  let F := projectedNetworkDartRail G ε hε hWidth
  let d (j : J) := vertexOccurrenceDart (C := C) hp j.1 j.2
  let t₀ (j : J) := vertexOccurrenceParameter j.2 0
  let s (j : J) (t : I) := originalVertexDartLongitude (C := C) p hp (K.dart j.1)
    (vertexOccurrenceParameter j.2 t)
  let P (j : J) (t r : I) := K.railPoint j.1 j.2 (s j t) (ε/2*r.val)
  have hSNonneg (j : J) (t : I) : 0 ≤ s j t :=
    (originalVertexDartLongitude_nonneg p hp (K.dart j.1) _).1
  have hSInj (j : J) : Injective (s j) :=
    (originalVertexDartLongitude_injective p hp (K.dart j.1)).comp
      (vertexOccurrenceParameter j.2).injective
  have hSZero (j : J) : s j (t₀ j) = 0 := by
    unfold s t₀
    rw [vertexOccurrenceParameter_involution,originalVertexDartLongitude_zero]
  have hPos : 0 < ε/2 := half_pos hε
  have hNear (j : J) : ∃ U W : Set I, IsOpen U ∧ t₀ j ∈ U ∧ IsOpen W ∧ 0 ∈ W ∧
      ∀ t ∈ U, ∀ r ∈ W, P j t r ∈ K.chart.target ∧ F (d j) (t,r) = K.chart.symm (P j t r) := by
    have h := projectedNetworkDartRail_occurrence_germ G ε hε hWidth hp j.1 j.2
    obtain ⟨U,W,hU,htU,hW,hW₀,hSub⟩ := mem_nhds_prod_iff'.mp h
    refine ⟨U,W,hU,htU,hW,hW₀,?_⟩
    intro t ht r hr
    exact @hSub (t,r) ⟨ht,hr⟩
  choose U W hU htU hW hW₀ hFormula using hNear
  have hRadial : {r : I | ∀ j, r ∈ W j} ∈ 𝓝 (0 : I) :=
    eventually_all.2 (fun j => (hW j).mem_nhds (hW₀ j))
  obtain ⟨η,hη,hRadial'⟩ := Metric.mem_nhds_iff.mp hRadial
  have hR (r : I) (hr : r.val < η) (j : J) : r ∈ W j := hRadial' (by
    change dist r.val (0 : ℝ) < η
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg r.property.1] using hr) j
  let T : Set (NetworkDart N × I) := ⋃ j : J, {d j} ×ˢ U j
  have hT : IsOpen T := isOpen_iUnion (fun j => (isOpen_discrete _).prod (hU j))
  have hFibre (q : NetworkDart N × I) (hq : dartPoint N q = p) : q ∈ T := by
    obtain ⟨i,b,hq⟩ := exists_vertexOccurrence_of_dartPoint (C := C) hp q hq
    rw [hq]
    exact mem_iUnion.mpr ⟨(i,b),⟨rfl,htU (i,b)⟩⟩
  have hSource : p ∈ K.chart.source := K.center_mem_chart.1
  constructor
  · refine ⟨T,K.chart.source,η,hT,K.chart.open_source,hSource,hη,hFibre,?_,?_⟩
    · intro q hq r hr₀ hr _
      obtain ⟨j,hj,hqt⟩ := mem_iUnion.mp hq
      have hD : q.1 = d j := hj
      obtain ⟨hP,hF⟩ := hFormula j q.2 hqt r (hR r hr j)
      rw [hD,hF]
      exact K.railPoint_away j.1 j.2 (s j q.2) (ε/2*r.val)
        (hSNonneg j q.2) (mul_pos hPos hr₀) hP
    · intro q hq q' hq' r r' hr₀ hr hr'₀ hr' _ _ he
      obtain ⟨j,hj,hqt⟩ := mem_iUnion.mp hq
      obtain ⟨k,hk,hqt'⟩ := mem_iUnion.mp hq'
      have hD : q.1 = d j := hj
      have hD' : q'.1 = d k := hk
      obtain ⟨hP,hF⟩ := hFormula j q.2 hqt r (hR r hr j)
      obtain ⟨hP',hF'⟩ := hFormula k q'.2 hqt' r' (hR r' hr' k)
      rw [hD,hD',hF,hF'] at he
      have hEqual : P j q.2 r = P k q'.2 r' := K.chart.symm.injOn hP hP' he
      have hRails : K.model.rail j.1 j.2 (s j q.2,ε/2*r.val) =
          K.model.rail k.1 k.2 (s k q'.2,ε/2*r'.val) := add_left_cancel hEqual
      obtain ⟨hR,hSide⟩ := K.model.fibre j.1 k.1 j.2 k.2 (s j q.2) (s k q'.2)
        (ε/2*r.val) (ε/2*r'.val) (hSNonneg j q.2) (hSNonneg k q'.2)
        (mul_pos hPos hr₀) (mul_pos hPos hr'₀) hRails
      refine ⟨?_,Subtype.ext (mul_left_cancel₀ hPos.ne' hR)⟩
      rcases hSide with ⟨hI,hB,hS⟩ | ⟨hS,hS',hSeam⟩
      · have hjk : j = k := Prod.ext hI hB
        subst k
        have hQ : q = q' := Prod.ext (hD.trans hD'.symm) (hSInj j hS)
        rw [hQ]
      · have hQ : q = (d j,t₀ j) := Prod.ext hD (hSInj j (hS.trans (hSZero j).symm))
        have hQ' : q' = (d k,t₀ k) := Prod.ext hD' (hSInj k (hS'.trans (hSZero k).symm))
        rw [hQ,hQ']
        rcases hSeam with ⟨hB,hB',hStep⟩ | ⟨hB,hB',hStep⟩
        · have he₀ : (d j,t₀ j) = (reverseDart N (K.dart j.1).val,1) := by
            simp [d,t₀,K,vertexOccurrenceDart,vertexOccurrenceParameter_origin,hB]
          have he₁ : (d k,t₀ k) = ((K.dart k.1).val,0) := by
            simp [d,t₀,K,vertexOccurrenceDart,vertexOccurrenceParameter_origin,hB']
          rw [he₀,he₁,←hStep]
          exact K.original_dart_seam j.1
        · have he₀ : (d j,t₀ j) = ((K.dart j.1).val,0) := by
            simp [d,t₀,K,vertexOccurrenceDart,vertexOccurrenceParameter_origin,hB]
          have he₁ : (d k,t₀ k) = (reverseDart N (K.dart k.1).val,1) := by
            simp [d,t₀,K,vertexOccurrenceDart,vertexOccurrenceParameter_origin,hB']
          rw [he₀,he₁,←hStep]
          exact (K.original_dart_seam k.1).symm
  · intro κ hκ
    have hCut (j : J) : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) δ, ∃ t ∈ U j, s j t = u :=
      exists_small_original_vertex_longitudes hp j.1 j.2 (U j) (hU j) (htU j)
    choose δ hδ hCut' using hCut
    have hDelta : {r : ℝ | ∀ j, r < δ j} ∈ 𝓝 (0 : ℝ) :=
      eventually_all.2 (fun j => Iio_mem_nhds (hδ j))
    obtain ⟨S,hS,hDelta'⟩ := Metric.mem_nhds_iff.mp hDelta
    have hAll (j : J) (v : ℝ) (hv₀ : 0 ≤ v) (hvS : v < S) : v < δ j :=
      hDelta' (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg hv₀] using hvS) j
    let H := (ε/2)*min (min κ η) 1
    have hH : 0 < H := mul_pos hPos (lt_min (lt_min hκ hη) zero_lt_one)
    obtain ⟨V,hV,hpV,hCover⟩ := K.exists_railPoint_cover S H hS hH
    refine ⟨V,hV,hpV,?_⟩
    intro y hy
    obtain ⟨i,b,v,r,hv₀,hvS,hr₀,hrH,_,he⟩ := hCover y hy
    let j : J := (i,b)
    obtain ⟨t,ht,htS⟩ := hCut' j v ⟨hv₀,(hAll j v hv₀ hvS).le⟩
    have hr' : r/(ε/2) < min (min κ η) 1 := (div_lt_iff₀ hPos).mpr
      (by simpa [H,mul_comm] using hrH)
    let u : I := ⟨r/(ε/2),div_nonneg hr₀ hPos.le,(hr'.trans_le (min_le_right _ _)).le⟩
    have huκ : u.val < κ := (hr'.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    have huη : u.val < η := (hr'.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    have hrEq : ε/2*u.val = r := by
      change ε/2*(r/(ε/2)) = r
      rw [mul_comm,div_mul_cancel₀ _ hPos.ne']
    have hFU := (hFormula j t ht u (hR u huη j)).2
    change F (d j) (t,u) = K.chart.symm (K.railPoint i b (s j t) (ε/2*u.val)) at hFU
    rw [htS,hrEq,he] at hFU
    exact mem_iUnion.mpr ⟨d j,⟨(t,u),huκ,hFU⟩⟩

end WP.V5.Stage1.GeodesicNeighborhood
