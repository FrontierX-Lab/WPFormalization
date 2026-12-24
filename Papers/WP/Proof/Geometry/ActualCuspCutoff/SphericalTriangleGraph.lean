import Papers.WP.Proof.Geometry.ActualCuspCutoff.BowditchFilledTriangulation
import Papers.WP.Proof.Topology.StandardOrientableModel

/-! Draw the actual one-skeleton by its barycentric edges, avoiding a
face barycenter, and use stereographic projection of the sphere. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Set
open scoped Classical BigOperators

namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.MeasuredGeometry
open LeanEval.Topology.ClassificationOfSurfaces

/-- A graph admits a drawing by simple arcs whose interiors miss all
vertices and all other edge interiors. -/
def HasPlanarGraphDrawing {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (point : V → ℂ), Function.Injective point ∧
    ∃ (arc : G.edgeSet → Icc (0 : ℝ) 1 → ℂ),
      (∀ e, Continuous (arc e) ∧ Function.Injective (arc e)) ∧
      (∀ (e : G.edgeSet) v, v ∈ e.val ↔
        ∃ t : Icc (0 : ℝ) 1, (t.val = 0 ∨ t.val = 1) ∧ arc e t = point v) ∧
      (∀ (e : G.edgeSet) (t : Icc (0 : ℝ) 1), t.val ∈ Ioo (0 : ℝ) 1 →
        ∀ v, arc e t ≠ point v) ∧
      Pairwise (fun e f => Disjoint
        (arc e '' {t : Icc (0 : ℝ) 1 | t.val ∈ Ioo (0 : ℝ) 1})
        (arc f '' {t : Icc (0 : ℝ) 1 | t.val ∈ Ioo (0 : ℝ) 1}))

private def pointOfWeights (b : Fin 3 → ℝ) (hNonneg : ∀ j, 0 ≤ b j)
    (hSum : ∑ j, b j = 1) : referenceTriangle :=
  ⟨(Real.sqrt 3*(b 2/2), b 1+b 2/2), by
    rw [Fin.sum_univ_three] at hSum
    have hS : 0 < Real.sqrt (3 : ℝ) := by positivity
    have hDiv : Real.sqrt 3*(b 2/2)/Real.sqrt 3 = b 2/2 := by field_simp
    dsimp [referenceTriangle]
    rw [hDiv]
    refine ⟨⟨mul_nonneg hS.le (div_nonneg (hNonneg 2) (by norm_num)), ?_⟩, by linarith [hNonneg 1], by linarith [hNonneg 0]⟩
    apply mul_le_mul_of_nonneg_left _ hS.le
    linarith [hNonneg 0,hNonneg 1]⟩

private theorem referenceBarycentric_pointOfWeights (b : Fin 3 → ℝ) (hNonneg : ∀ j, 0 ≤ b j)
    (hSum : ∑ j, b j = 1) (j : Fin 3) :
    referenceBarycentric (pointOfWeights b hNonneg hSum).val j = b j := by
  rw [Fin.sum_univ_three] at hSum
  have hS : 0 < Real.sqrt (3 : ℝ) := by positivity
  have hDiv : Real.sqrt 3*(b 2/2)/Real.sqrt 3 = b 2/2 := by field_simp
  have hDiv' : 2*(Real.sqrt 3*(b 2/2))/Real.sqrt 3 = b 2 := by field_simp
  fin_cases j
  · simp [referenceBarycentric,pointOfWeights,hDiv]
    linarith
  · simp [referenceBarycentric,pointOfWeights,hDiv]
  · simp [referenceBarycentric,pointOfWeights,hDiv']

private def unitVertexWeight {V : Type*} (a : V) (v : V) : ℝ :=
  if a = v then 1 else 0

private def edgeWeight {V : Type*} (a b : V) (t : ℝ) (v : V) : ℝ :=
  if a = v then 1-t else if b = v then t else 0

private theorem edgeWeight_zero {V : Type*} (a b v : V) :
    edgeWeight a b 0 v = unitVertexWeight a v := by
  by_cases h : a = v <;> simp [edgeWeight,unitVertexWeight,h]

private theorem edgeWeight_one {V : Type*} (a b v : V) (h : a ≠ b) :
    edgeWeight a b 1 v = unitVertexWeight b v := by
  by_cases ha : a = v
  · subst v
    simp [edgeWeight,unitVertexWeight,Ne.symm h]
  · simp [edgeWeight,unitVertexWeight,ha]

private theorem edgeWeight_ne_zero {V : Type*} {a b v : V} {t : ℝ} (ht : t ∈ Ioo 0 1) :
    edgeWeight a b t v ≠ 0 ↔ a = v ∨ b = v := by
  by_cases ha : a = v
  · simp [edgeWeight,ha,sub_ne_zero.mpr ht.2.ne']
  · by_cases hb : b = v
    · simp [edgeWeight,ha,hb,ht.1.ne']
    · simp [edgeWeight,ha,hb]

private theorem edgeWeight_mem_realization {I V : Type*} (verts : I → Fin 3 → V)
    (hInjective : ∀ i, Function.Injective (verts i)) {a b : V}
    (hAdj : (triangleOneSkeleton verts).Adj a b) (t : Icc (0 : ℝ) 1) :
    edgeWeight a b t.val ∈ triangleRealization verts := by
  obtain ⟨hne,i,j,k,ha,hb⟩ := hAdj
  have hloc : j ≠ k := fun h => hne (ha.symm.trans (h ▸ hb))
  let q : Fin 3 → ℝ := edgeWeight j k t.val
  have hq : ∀ l, 0 ≤ q l := by
    intro l
    dsimp [q,edgeWeight]
    split_ifs
    · exact sub_nonneg.mpr t.property.2
    · exact t.property.1
    · exact le_rfl
  have hSum : ∑ l, q l = 1 := by
    have h' : ∀ l, q l = (if l = j then 1-t.val else 0) + (if l = k then t.val else 0) := by
      intro l
      by_cases hj : l = j
      · subst l
        simp [q,edgeWeight,hloc]
      · by_cases hk : l = k
        · subst l
          simp [q,edgeWeight,hloc,Ne.symm hloc]
        · simp [q,edgeWeight,hj,hk,Ne.symm hj,Ne.symm hk]
    simp_rw [h']
    rw [Finset.sum_add_distrib]
    simp
  refine mem_iUnion.mpr ⟨i,pointOfWeights q hq hSum,?_⟩
  funext v
  unfold faceVertexWeight
  simp_rw [referenceBarycentric_pointOfWeights]
  by_cases h : ∃ l, verts i l = v
  · obtain ⟨l,hl⟩ := h
    rw [Finset.sum_eq_single l]
    · have h1 : a = v ↔ j = l := by
        rw [←ha,←hl,(hInjective i).eq_iff]
      have h2 : b = v ↔ k = l := by
        rw [←hb,←hl,(hInjective i).eq_iff]
      by_cases hj : j = l <;> by_cases hk : k = l <;> simp [q,edgeWeight,hl,h1,h2,hj,hk]
    · intro m _ hm
      rw [ite_eq_right (fun he => hm (hInjective i (he.trans hl.symm)))]
    · simp
  · push Not at h
    have h1 : a ≠ v := ha ▸ h j
    have h2 : b ≠ v := hb ▸ h k
    simp [edgeWeight,h,h1,h2]

private theorem graph_edge_endpoints {I V : Type*} (verts : I → Fin 3 → V)
    (e : (triangleOneSkeleton verts).edgeSet) :
    ∃ a b, e.val = s(a,b) ∧ (triangleOneSkeleton verts).Adj a b := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨a,b,rfl,(SimpleGraph.mem_edgeSet _).mp he⟩

private theorem faceCenter_weight_ne_zero {V : Type*} (verts : Fin 3 → V)
    (hInjective : Function.Injective verts) (j : Fin 3) :
    faceVertexWeight verts
      (pointOfWeights (fun _ => 1/3) (fun _ => by norm_num) (by simp)).val
      (verts j) ≠ 0 := by
  unfold faceVertexWeight
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl,referenceBarycentric_pointOfWeights]
    norm_num
  · intro k _ hk
    simp [show verts k ≠ verts j from fun h => hk (hInjective h)]
  · simp

private theorem sphere_puncture_injective_plane_map (p : SphereRepresentative) :
    ∃ f : ({p}ᶜ : Set SphereRepresentative) → ℂ, Continuous f ∧ Function.Injective f := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  let h := stereographic' 2 p
  have hSource : h.source = {p}ᶜ := stereographic'_source p
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x =>
    Complex.equivRealProdCLM.symm (x.ofLp 0,x.ofLp 1)
  have hg : Continuous g := Complex.equivRealProdCLM.symm.continuous.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
  have hgInj : Function.Injective g := by
    intro x y hxy
    have he := Complex.equivRealProdCLM.symm.injective hxy
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext j
    fin_cases j
    · exact (Prod.mk.inj he).1
    · exact (Prod.mk.inj he).2
  have hh : Continuous (fun x : ({p}ᶜ : Set SphereRepresentative) => h x.val) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    rw [←hSource]
    exact h.continuousOn
  refine ⟨fun x => g (h x.val),hg.comp hh,?_⟩
  intro x y he
  apply Subtype.ext
  apply h.injOn
  · rw [hSource]; exact x.property
  · rw [hSource]; exact y.property
  · exact hgInj he

/-- The actual triangulation gives a planar drawing of its own graph.
Every edge is drawn from its two global barycentric coordinates, and
stereographic projection removes a point strictly inside a face. -/
theorem spherical_triangulation_planar (X : ProperPointedMeasured) (A L : NNReal) (D : ℝ)
    (T : ClosedSurfaceTriangulation X A L D)
    (hSphere : Nonempty (X ≃ₜ WP.Topology.StandardOrientable.model 0 0)) :
    HasPlanarGraphDrawing (triangleOneSkeleton T.vertices) := by
  obtain ⟨P⟩ := hSphere
  let H := T.homeomorph
  let eSphere := H.trans (P.trans WP.Topology.StandardOrientable.sphereModelHomeomorph)
  let G := triangleOneSkeleton T.vertices
  obtain ⟨i,p,_⟩ := mem_iUnion.mp (H.symm X.root).property
  let mid := pointOfWeights (fun _ => 1/3) (fun _ => by norm_num) (by simp)
  let c : triangleRealization T.vertices :=
    ⟨faceVertexWeight (T.vertices i) mid.val,mem_iUnion.mpr ⟨i,mid,rfl⟩⟩
  obtain ⟨f,hF,hFinj⟩ := sphere_puncture_injective_plane_map (eSphere c)
  have hNotCenter {x : triangleRealization T.vertices} (a b : T.Vertex)
      (hx : ∀ v, a ≠ v → b ≠ v → x.val v = 0) : x ≠ c := by
    have hne : ∃ j : Fin 3, a ≠ T.vertices i j ∧ b ≠ T.vertices i j := by
      by_contra! h
      have hh (j : Fin 3) : a = T.vertices i j ∨ b = T.vertices i j := by
        by_cases hj : a = T.vertices i j
        · exact Or.inl hj
        · exact Or.inr (h j hj)
      have h01 : T.vertices i 0 ≠ T.vertices i 1 := (T.vertexDistinct i).ne (by decide)
      have h02 : T.vertices i 0 ≠ T.vertices i 2 := (T.vertexDistinct i).ne (by decide)
      have h12 : T.vertices i 1 ≠ T.vertices i 2 := (T.vertexDistinct i).ne (by decide)
      rcases hh 0 with h0|h0 <;> rcases hh 1 with h1|h1 <;> rcases hh 2 with h2|h2 <;>
        first
        | exact h01 (h0.symm.trans h1)
        | exact h02 (h0.symm.trans h2)
        | exact h12 (h1.symm.trans h2)
    obtain ⟨j,hja,hjb⟩ := hne
    intro he
    have hc : c.val (T.vertices i j) = 0 := he ▸ hx _ hja hjb
    exact faceCenter_weight_ne_zero (T.vertices i) (T.vertexDistinct i) j hc
  let plane (x : triangleRealization T.vertices) (hx : x ≠ c) : ℂ :=
    f ⟨eSphere x,fun he => hx (eSphere.injective he)⟩
  have hPlane {x y : triangleRealization T.vertices} (hx : x ≠ c) (hy : y ≠ c) :
      plane x hx = plane y hy ↔ x = y := by
    constructor
    · intro he
      exact eSphere.injective (congrArg Subtype.val (hFinj he))
    · rintro rfl
      rfl
  choose a b hEdge hAdj using graph_edge_endpoints T.vertices
  have hab (e : G.edgeSet) : a e ≠ b e := (hAdj e).1
  let rawVertex (v : T.Vertex) : triangleRealization T.vertices :=
    H.symm (realizedTriangleVertex T.vertices H T.vertexCover v)
  have hV (v z : T.Vertex) : (rawVertex v).val z = unitVertexWeight v z := by
    simp [rawVertex,realizedTriangleVertex,unitVertexWeight]
  let rawEdge (e : G.edgeSet) (t : Icc (0 : ℝ) 1) : triangleRealization T.vertices :=
    ⟨edgeWeight (a e) (b e) t.val,edgeWeight_mem_realization T.vertices T.vertexDistinct (hAdj e) t⟩
  have hVCenter (v : T.Vertex) : rawVertex v ≠ c :=
    hNotCenter v v (fun z hz _ => by simp [hV,unitVertexWeight,hz])
  have hECenter (e : G.edgeSet) (t : Icc (0 : ℝ) 1) : rawEdge e t ≠ c :=
    hNotCenter (a e) (b e) (fun v ha hb => by simp [rawEdge,edgeWeight,ha,hb])
  let vertex (v : T.Vertex) := plane (rawVertex v) (hVCenter v)
  let arc (e : G.edgeSet) (t : Icc (0 : ℝ) 1) := plane (rawEdge e t) (hECenter e t)
  have hVinj : Function.Injective rawVertex := by
    intro v w he
    by_contra hw
    have he' := congrArg (fun q : triangleRealization T.vertices => q.val v) he
    simp [hV,unitVertexWeight,Ne.symm hw] at he'
  have hEA (e : G.edgeSet) (t : Icc (0 : ℝ) 1) (ht : t.val = 0) :
      rawEdge e t = rawVertex (a e) := by
    apply Subtype.ext
    funext v
    simp [rawEdge,ht,hV,edgeWeight_zero]
  have hEB (e : G.edgeSet) (t : Icc (0 : ℝ) 1) (ht : t.val = 1) :
      rawEdge e t = rawVertex (b e) := by
    apply Subtype.ext
    funext v
    simp [rawEdge,ht,hV,edgeWeight_one _ _ _ (hab e)]
  have hSupport (e : G.edgeSet) (t : Icc (0 : ℝ) 1) (ht : t.val ∈ Ioo (0 : ℝ) 1)
      (v : T.Vertex) : (rawEdge e t).val v ≠ 0 ↔ v ∈ e.val := by
    rw [hEdge e,Sym2.mem_iff]
    simpa [rawEdge,eq_comm] using (edgeWeight_ne_zero (a:=a e) (b:=b e) (v:=v) ht)
  refine ⟨vertex,fun v w h => hVinj ((hPlane (hVCenter v) (hVCenter w)).mp h),arc,?_,?_,?_,?_⟩
  · intro e
    constructor
    · have hR : Continuous (rawEdge e) := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro v
        unfold edgeWeight
        split_ifs
        · exact continuous_const.sub continuous_subtype_val
        · exact continuous_subtype_val
        · exact continuous_const
      exact hF.comp ((eSphere.continuous.comp hR).subtype_mk _)
    · intro t s he
      have hR := (hPlane (hECenter e t) (hECenter e s)).mp he
      have hAt := congrArg (fun q : triangleRealization T.vertices => q.val (a e)) hR
      apply Subtype.ext
      simpa [rawEdge,edgeWeight] using hAt
  · intro e v
    rw [hEdge e,Sym2.mem_iff]
    constructor
    · rintro (rfl|rfl)
      · refine ⟨⟨0,by simp⟩,Or.inl rfl,?_⟩
        exact (hPlane _ _).mpr (hEA e _ rfl)
      · refine ⟨⟨1,by simp⟩,Or.inr rfl,?_⟩
        exact (hPlane _ _).mpr (hEB e _ rfl)
    · rintro ⟨t,ht,he⟩
      have hR := (hPlane (hECenter e t) (hVCenter v)).mp he
      rcases ht with ht|ht
      · exact Or.inl (hVinj (hR.symm.trans (hEA e t ht)))
      · exact Or.inr (hVinj (hR.symm.trans (hEB e t ht)))
  · intro e t ht v he
    have hR := (hPlane (hECenter e t) (hVCenter v)).mp he
    have hAv : v = a e := by
      have hMem : a e ∈ e.val := by simp [hEdge e,Sym2.mem_iff]
      have hAt := (hSupport e t ht (a e)).mpr hMem
      simpa [hR,hV,unitVertexWeight] using hAt
    have hBv : v = b e := by
      have hMem : b e ∈ e.val := by simp [hEdge e,Sym2.mem_iff]
      have hAt := (hSupport e t ht (b e)).mpr hMem
      simpa [hR,hV,unitVertexWeight] using hAt
    exact hab e (hAv.symm.trans hBv)
  · intro e f hne
    apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,he⟩
    have hR := (hPlane (hECenter f s) (hECenter e t)).mp he
    have hEq : ∀ v, v ∈ e.val ↔ v ∈ f.val := fun v =>
      (hSupport e t ht v).symm.trans (hR ▸ hSupport f s hs v)
    have hPairs : a e = a f ∨ a e = b f := by
      simpa [hEdge f,Sym2.mem_iff] using (hEq (a e)).mp (by simp [hEdge e,Sym2.mem_iff])
    have hPairs' : b e = a f ∨ b e = b f := by
      simpa [hEdge f,Sym2.mem_iff] using (hEq (b e)).mp (by simp [hEdge e,Sym2.mem_iff])
    apply hne
    apply Subtype.ext
    rw [hEdge e,hEdge f,Sym2.eq_iff]
    rcases hPairs with ha|ha <;> rcases hPairs' with hb|hb
    · exact False.elim (hab e (ha.trans hb.symm))
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨ha,hb⟩
    · exact False.elim (hab e (ha.trans hb.symm))

end WP.V5.CuspOpening
