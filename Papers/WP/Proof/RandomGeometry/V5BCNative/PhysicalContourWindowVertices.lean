import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourWindowCount
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor

/-! Match the counted two-step ancestor blocks to the original radius-two
paired-side neighborhood of each finite triangle. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC
open Common CyclicReroot HeadBlob FirstCut WP.V5.Brownian.BC.Geometry

private def vertexHasPrefixAtDepth (c : Code) (p : List Bool) (k : ℕ) (v : Vertex c) : Prop :=
  ∃ q, v.val = some q ∧ p <+: q ∧ p.length+k ≤ q.length

private theorem vertexHasPrefixAtDepth_mono {c : Code} {p : List Bool} {a b : ℕ} {v : Vertex c}
    (hab : a ≤ b) (h : vertexHasPrefixAtDepth c p b v) : vertexHasPrefixAtDepth c p a v := by
  obtain ⟨q,hq,hp,hlen⟩ := h
  exact ⟨q,hq,hp,(Nat.add_le_add_left hab _).trans hlen⟩

private theorem contourNeighbor_prefix {c : Code} {p : List Bool} {k : ℕ} {v w : Vertex c}
    (h : vertexHasPrefixAtDepth c p (k+1) v) (hNeighbor : contourNeighbors c v w) :
    vertexHasPrefixAtDepth c p k w := by
  obtain ⟨q,hv,hPref,hLen⟩ := h
  obtain ⟨j,m,hAdj|hAdj⟩ := hNeighbor
  · obtain ⟨_,r,hw,hR⟩ := hAdj
    rcases hR with ⟨_,hnone,_⟩ | ⟨a,b,hr,ha,_⟩
    · rw [hv] at hnone
      contradiction
    · have he : a = q := Option.some.inj (ha.symm.trans hv)
      rw [he] at hr
      rw [hr] at hw
      refine ⟨q++[b],hw,hPref.trans ⟨[b],rfl⟩,?_⟩
      simp only [List.length_append,List.length_singleton]
      omega
  · obtain ⟨_,r,hChild,hR⟩ := hAdj
    have he : r = q := Option.some.inj (hChild.symm.trans hv)
    subst r
    rcases hR with ⟨hQ,_,_⟩ | ⟨a,b,hQ,hw,_⟩
    · rw [hQ,List.length_nil] at hLen
      omega
    · have hALen : p.length+k ≤ a.length := by
        rw [hQ,List.length_append,List.length_singleton] at hLen
        omega
      have hp' := List.prefix_iff_eq_take.mp hPref
      rw [hQ,List.take_append_of_le_length (show p.length ≤ a.length by omega)] at hp'
      exact ⟨a,hw,List.prefix_iff_eq_take.mpr hp',hALen⟩

/-- Every actual edge within distance two of a triangle is below
that triangle address's two-step ancestor. -/
theorem finiteContourTwoStepAncestor_prefix_of_edge
    (t : FiniteTree) (p e : Edge (.inl t))
    (h : finiteContourEdgeWithinTwo t (addressVertex (.inl t) p.val p.property) e) :
    contourTwoStepAncestor p.val <+: e.val := by
  by_cases hShort : p.val.length ≤ 2
  · rw [contourTwoStepAncestor,Nat.sub_eq_zero_of_le hShort,List.take_zero]
    exact ⟨e.val,rfl⟩
  let q := contourTwoStepAncestor p.val
  let v := addressVertex (.inl t) p.val p.property
  have hFront : q <+: p.val := ⟨p.val.drop (p.val.length-2),List.take_append_drop _ _⟩
  have hLen : q.length+2 ≤ p.val.length := by
    have hLen' : q.length = p.val.length-2 := by
      simp only [q,contourTwoStepAncestor,List.length_take,Nat.min_eq_left (Nat.sub_le _ _)]
    omega
  have hV : vertexHasPrefixAtDepth (.inl t) q 2 v := ⟨p.val,rfl,hFront,hLen⟩
  have hNear (w : Vertex (.inl t)) (hw : contourVertexWithinTwo (.inl t) v w) :
      vertexHasPrefixAtDepth (.inl t) q 0 w := by
    rcases hw with rfl | hOne | ⟨u,h1,h2⟩
    · exact vertexHasPrefixAtDepth_mono (by decide) hV
    · exact vertexHasPrefixAtDepth_mono (by decide) (contourNeighbor_prefix hV hOne)
    · exact contourNeighbor_prefix (contourNeighbor_prefix hV h1) h2
  obtain ⟨a,b,j,k,hB,hAdj,ha|hb⟩ := h
  · obtain ⟨r,hr,hPref,_⟩ := hNear a ha
    obtain ⟨_,s,hs,hPair⟩ := hAdj
    have he : e.val = s := Option.some.inj (hB.symm.trans hs)
    rcases hPair with ⟨_,hnone,_⟩ | ⟨r',bit,hs',hr',_⟩
    · rw [hr] at hnone
      contradiction
    · have he' : r' = r := Option.some.inj (hr'.symm.trans hr)
      rw [he,hs',he']
      exact hPref.trans ⟨[bit],rfl⟩
  · obtain ⟨r,hr,hPref,_⟩ := hNear b hb
    exact (Option.some.inj (hr.symm.trans hB)) ▸ hPref

/-- The actual graph addresses are the visited addresses of the finite
decoded original tree. -/
theorem finiteContourAddresses_iff (t : FiniteTree) (p : List Bool) :
    p ∈ contourAddresses (decode t.1 t.2) ↔ ValidAddress (.inl t) p := by
  rw [mem_contourAddresses_iff]
  change (treeAfter (decode t.1 t.2) p).isSome = true ↔
    (traceFrom (.inl t) (.finite (decode t.1 t.2),0) p).isSome = true
  rw [traceFrom_finite_isSome]

/-- A complete discrete window contains the entire two-step neighborhood
of every counted actual vertex, with a quantitative cardinality bound. -/
private theorem finiteContour_radius_two_complete_discrete_vertices_addressed (t : FiniteTree) {a b : ℕ}
    (hb : b ≤ (finiteContourEdgeVisits t).length) :
    ∃ G : Finset (Vertex (.inl t)),
      b-a ≤ 2*G.card+32*contourStackHeight (decode t.1 t.2) ∧
      (∀ v ∈ G, ∃ p, v.val = some p) ∧
      ∀ v ∈ G, ∀ e : Edge (.inl t), finiteContourEdgeWithinTwo t v e →
        ∀ i : Fin (finiteContourEdgeVisits t).length,
          ((finiteContourEdgeVisits t).get i).1 = e.val → a ≤ i.val ∧ i.val < b := by
  let T := decode t.1 t.2
  let Q := contourTwoStepCompleteAddresses T a b
  let f : Q ↪ Vertex (.inl t) :=
    ⟨fun p => addressVertex (.inl t) p.val ((finiteContourAddresses_iff t p.val).mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).1),
      fun p r he => Subtype.ext (Option.some.inj (congrArg Subtype.val he))⟩
  let G := Q.attach.map f
  refine ⟨G,?_,?_,?_⟩
  · simpa only [G,Finset.card_map,Finset.card_attach] using
      contourTwoStepCompleteAddresses_card_lower T (a:=a) hb
  · intro v hv
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hv
    exact ⟨p.val,rfl⟩
  · intro v hv e hNear i hI
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hv
    let p' : Edge (.inl t) := ⟨p.val,(finiteContourAddresses_iff t p.val).mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).1⟩
    have hPref := finiteContourTwoStepAncestor_prefix_of_edge t p' e hNear
    let w := (finiteContourEdgeVisits t).get i
    have hW : (contourEdgeVisits T)[i.val]? = some w := List.getElem?_eq_getElem i.isLt
    change w.1 = e.val at hI
    exact contourTwoStepComplete_visit_in_window p.property hW (hI.symm ▸ hPref)

/-- The complete discrete window bound, with the geometric edge
condition expressed in the original finite contour. -/
theorem finiteContour_radius_two_complete_discrete_vertices (t : FiniteTree) {a b : ℕ}
    (hb : b ≤ (finiteContourEdgeVisits t).length) :
    ∃ G : Finset (Vertex (.inl t)),
      b-a ≤ 2*G.card+32*contourStackHeight (decode t.1 t.2) ∧
      ∀ v ∈ G, ∀ e : Edge (.inl t), finiteContourEdgeWithinTwo t v e →
        ∀ i : Fin (finiteContourEdgeVisits t).length,
          ((finiteContourEdgeVisits t).get i).1 = e.val → a ≤ i.val ∧ i.val < b := by
  obtain ⟨G,card,_,edges⟩ := finiteContour_radius_two_complete_discrete_vertices_addressed t (a:=a) hb
  exact ⟨G,card,edges⟩

/-- The counted vertices in the original normalized contour window
are actual decoded subtrees, with their full radius-two visits. -/
theorem finiteContour_radius_two_complete_vertices_addressed (t : FiniteTree) (s u : I) :
    ∃ G : Finset (Vertex (.inl t)),
      2*(t.1.numLeaves:ℝ)*((u:ℝ)-(s:ℝ)) ≤
        (G.card:ℝ)+16*(contourStackHeight (decode t.1 t.2):ℝ)+2 ∧
      (∀ v ∈ G, ∃ p, v.val = some p) ∧
      ∀ v ∈ G, ∀ e : Edge (.inl t), finiteContourEdgeWithinTwo t v e →
        finiteContourEdgeFullyVisited t e s u := by
  let L := (finiteContourEdgeVisits t).length
  let a := Nat.ceil ((L:ℝ)*(s:ℝ))
  let b := Nat.floor ((L:ℝ)*(u:ℝ))
  have hL : L = 4*t.1.numLeaves-2 := finiteContourEdgeVisits_length t
  have hN := t.1.numLeaves_pos
  have hL_pos : 0 < L := by omega
  have hL₀ : 0 < (L:ℝ) := Nat.cast_pos.mpr hL_pos
  have hLreal : (L:ℝ) = 4*(t.1.numLeaves:ℝ)-2 := by
    rw [hL,Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
  have hA₀ : 0 ≤ (L:ℝ)*(s:ℝ) := mul_nonneg hL₀.le s.property.1
  have hB₀ : 0 ≤ (L:ℝ)*(u:ℝ) := mul_nonneg hL₀.le u.property.1
  have hbF : (b:ℝ) ≤ (L:ℝ)*(u:ℝ) := Nat.floor_le hB₀
  have hb : b ≤ L := Nat.cast_le.mp <| hbF.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left u.property.2 hL₀.le)
  obtain ⟨G,hCard,hAddresses,hWindow⟩ :=
    finiteContour_radius_two_complete_discrete_vertices_addressed t (a:=a) hb
  refine ⟨G,?_,hAddresses,?_⟩
  · have haUpper : (a:ℝ) < (L:ℝ)*(s:ℝ)+1 := Nat.ceil_lt_add_one hA₀
    have hbLower : (L:ℝ)*(u:ℝ) < (b:ℝ)+1 := Nat.lt_floor_add_one _
    have hDiff : (b:ℝ)-(a:ℝ) ≤ ((b-a:ℕ):ℝ) := by
      by_cases h : a ≤ b
      · rw [Nat.cast_sub h]
      · have h' : (b:ℝ) ≤ (a:ℝ) := Nat.cast_le.mpr (le_of_not_ge h)
        linarith only [h',Nat.cast_nonneg (α:=ℝ) (b-a)]
    have hSteps : (L:ℝ)*((u:ℝ)-(s:ℝ)) ≤ ((b-a:ℕ):ℝ)+2 := by
      nlinarith only [haUpper,hbLower,hDiff]
    rw [hLreal] at hSteps
    have hCard' : ((b-a:ℕ):ℝ) ≤
        2*(G.card:ℝ)+32*(contourStackHeight (decode t.1 t.2):ℝ) := by exact_mod_cast hCard
    have hSpan : (u:ℝ)-(s:ℝ) ≤ 1 := by
      linarith only [u.property.2,s.property.1]
    nlinarith only [hSteps,hCard',hSpan]
  · intro v hv e hNear i hi
    obtain ⟨ha,hiB⟩ := hWindow v hv e hNear i hi
    change (s:ℝ) ≤ (i.val:ℝ)/(L:ℝ) ∧ ((i.val:ℝ)+1)/(L:ℝ) ≤ (u:ℝ)
    constructor
    · apply (le_div_iff₀ hL₀).mpr
      rw [mul_comm]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ha)
    · apply (div_le_iff₀ hL₀).mpr
      rw [mul_comm (u:ℝ)]
      have hI : (i.val:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hiB)
      exact hI.trans hbF

/-- The normalized original contour window contains a set of actually
fully visited radius-two vertices, with the leading cardinality term
and deterministic height error. -/
theorem finiteContour_radius_two_complete_vertices (t : FiniteTree) (s u : I) :
    ∃ G : Finset (Vertex (.inl t)),
      2*(t.1.numLeaves:ℝ)*((u:ℝ)-(s:ℝ)) ≤
        (G.card:ℝ)+16*(contourStackHeight (decode t.1 t.2):ℝ)+2 ∧
      ∀ v ∈ G, ∀ e : Edge (.inl t), finiteContourEdgeWithinTwo t v e →
        finiteContourEdgeFullyVisited t e s u := by
  obtain ⟨G,card,_,edges⟩ := finiteContour_radius_two_complete_vertices_addressed t s u
  exact ⟨G,card,edges⟩

end WP.V5.Brownian.BC
