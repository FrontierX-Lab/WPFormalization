import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteOriginHeightBounds
import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginCactusProposal.Target
import Papers.WP.Proof.RandomGeometry.V5BCNative.CompletionOriginBarrier.ChainBounds
import Mathlib.Data.List.Infix

/-! The original finite cactus inequality follows by bounding every link
of the original chain distance across the selected incoming seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ENNReal UpperHalfPlane

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry OriginCactusProposal CompletionOriginBarrier

private def vertexInPrefix {c : Code} (a : List Bool) (v : Vertex c) : Prop :=
  ∃ p : List Bool, v.val = some p ∧ a.IsPrefix p

private theorem vertexInPrefix_of_adjacentSides {c : Code} {a : List Bool}
    {v w : Vertex c} {j k : Fin 3} (h : AdjacentSides c v j w k) :
    vertexInPrefix a v → vertexInPrefix a w := by
  rintro ⟨q,hq,hPref⟩
  rcases h with ⟨_,p,hp,⟨_,hNil,_⟩ | ⟨r,b,rfl,hr,_⟩⟩
  · rw [hNil] at hq
    contradiction
  · have he : r = q := Option.some.inj (hr.symm.trans hq)
    subst r
    exact ⟨q++[b],hp,hPref.trans (List.prefix_append q [b])⟩

private theorem incoming_vertex_of_crossing {c : Code} {a : List Bool}
    {v w : Vertex c} {j k : Fin 3} (h : AdjacentSides c v j w k)
    (hv : ¬ vertexInPrefix a v) (hw : vertexInPrefix a w) : w.val = some a := by
  obtain ⟨p,hp,hPref⟩ := hw
  rcases h with ⟨_,p',hp',⟨hNil,_,_⟩ | ⟨q,b,hq,hv',_⟩⟩
  · have he : p = [] := (Option.some.inj (hp.symm.trans hp')).trans hNil
    subst p
    have hA : a = [] := hPref.eq_of_length_le (Nat.zero_le _)
    rwa [hA]
  · have he : p = q++[b] := (Option.some.inj (hp.symm.trans hp')).trans hq
    subst p
    have hLen : q.length < a.length := by
      by_contra! hh
      exact hv ⟨q,hv',(List.isPrefix_append_of_length hh).mp hPref⟩
    have hLe : (q++[b]).length ≤ a.length := by
      simp only [List.length_append,List.length_singleton]
      omega
    exact hp.trans (congrArg some (hPref.eq_of_length_le hLe).symm)

private theorem origin_height_le_of_glue_crossing (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : List Bool) (v : Vertex (.inl t.val)) (hv : v.val = some a)
    (x y : RawPoint (.inl t.val)) (h : GluePair (.inl t.val) x y)
    (hDiff : vertexInPrefix a x.1 ≠ vertexInPrefix a y.1) :
    finiteSignedOriginDistance t.val R (glueProjection (.inl t.val) R.geometry.regular.metric x) ≤
      finitePhysicalEdgeLevel t.val R v := by
  have hEq := projection_eq_of_glue (.inl t.val) R.geometry.regular.metric x y (Or.inl h)
  rcases h with ⟨u,w,j,k,s,hSide,rfl,rfl⟩ | ⟨u,s,_,rfl,rfl⟩
  · have hOut : ¬ vertexInPrefix a u := by
      intro hU
      exact hDiff (propext ⟨vertexInPrefix_of_adjacentSides hSide,fun _ => hU⟩)
    have hIn : vertexInPrefix a w := by
      by_contra hW
      exact hDiff (propext ⟨fun h => (hOut h).elim,fun h => (hW h).elim⟩)
    have hw : w = v := Subtype.ext ((incoming_vertex_of_crossing hSide hOut hIn).trans hv.symm)
    have hk : k = 0 := hSide.1
    subst w k
    rw [hEq]
    exact actual_finite_incoming_side_origin_height_le t R v _
  · exact (hDiff rfl).elim

private theorem edist_fin_le_sum {n : ℕ} (f : Fin (n+1) → ℝ) :
    edist (f 0) (f (Fin.last n)) ≤ ∑ i : Fin n, edist (f i.castSucc) (f i.succ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => f i.castSucc)
    exact (edist_triangle (f 0) (f (Fin.last n).castSucc) (f (Fin.last (n+1)))).trans
      (add_le_add (by simpa only [Fin.castSucc_zero,Fin.succ_castSucc] using h) le_rfl)

/-- The exact original finite chain metric dominates the positive height
excesses on both sides of an original subtree's incoming edge. -/
theorem actual_finite_origin_cactus : PriorFiniteCactusTarget := by
  intro t R
  have hLip := actual_finiteSignedOriginDistance_lipschitz t R
  refine ⟨hLip,?_⟩
  intro a v hv u w hu hw z q
  classical
  let c : Code := .inl t.val
  let A := R.geometry.regular.metric
  let h := finiteSignedOriginDistance t.val R
  let level := finitePhysicalEdgeLevel t.val R v
  let pen (x : GluedSurface c A) : ℝ := max 0 (h x-level)
  let φ (x : RawPoint c) := if vertexInPrefix a x.1 then pen (glueProjection c A x)
    else -pen (glueProjection c A x)
  have hShift : LipschitzWith 1 (fun x => h x-level) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq,sub_sub_sub_cancel_right] using hLip.dist_le_mul x y
  have hPLip : LipschitzWith 1 pen := hShift.const_max 0
  have hZero (x y : RawPoint c) (hG : GluePair c x y ∨ GluePair c y x) : φ x = φ y := by
    have he := projection_eq_of_glue c A x y hG
    by_cases hS : vertexInPrefix a x.1 = vertexInPrefix a y.1
    · simp only [φ,hS,he]
    · have hh : h (glueProjection c A x) ≤ level := by
        rcases hG with hG | hG
        · exact origin_height_le_of_glue_crossing t R a v hv x y hG hS
        · rw [he]
          exact origin_height_le_of_glue_crossing t R a v hv y x hG (Ne.symm hS)
      have hp : pen (glueProjection c A x) = 0 := max_eq_left (sub_nonpos.mpr hh)
      simp only [φ,←he,hp,neg_zero,ite_self]
  have hLink (x y : RawPoint c) : edist (φ x) (φ y) ≤ linkCost c x y := by
    by_cases hG : GluePair c x y ∨ GluePair c y x
    · rw [hZero x y hG,edist_self]
      exact zero_le
    · unfold linkCost
      rw [ite_eq_right hG]
      by_cases he : x.1 = y.1
      · rw [ite_eq_left he]
        rcases x with ⟨v₀,x⟩
        rcases y with ⟨w₀,y⟩
        change v₀ = w₀ at he
        subst w₀
        have hp := hPLip.dist_le_mul (pieceMap c A v₀ x) (pieceMap c A v₀ y)
        simp only [NNReal.coe_one,one_mul] at hp
        have hBound := hp.trans (piece_dist_le c A v₀ x y)
        change edist (if vertexInPrefix a v₀ then pen (pieceMap c A v₀ x)
          else -pen (pieceMap c A v₀ x)) (if vertexInPrefix a v₀ then pen (pieceMap c A v₀ y)
          else -pen (pieceMap c A v₀ y)) ≤ edist x.val y.val
        rw [edist_dist,edist_dist]
        apply ENNReal.ofReal_le_ofReal
        by_cases hI : vertexInPrefix a v₀
        · simpa only [ite_eq_left hI] using hBound
        · simpa only [ite_eq_right hI,dist_neg_neg] using hBound
      · rw [ite_eq_right he]
        exact le_top
  let x : RawPoint c := (u,z)
  let y : RawPoint c := (w,q)
  have hChain : edist (φ x) (φ y) ≤ chainEDistance c x y := by
    unfold chainEDistance
    refine le_iInf fun n => le_iInf fun p => ?_
    split_ifs with he
    · have hN : p (Fin.last n) = y := he.2
      rw [← he.1, ← hN]
      exact (edist_fin_le_sum (φ ∘ p)).trans (Finset.sum_le_sum fun i _ => hLink _ _)
    · exact le_top
  have hRaw := ENNReal.toReal_mono (A.finite x y) hChain
  rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at hRaw
  have h₀ : φ x = -pen (pieceMap c A u z) := by
    have hU : ¬ vertexInPrefix a u := hu
    exact ite_eq_right hU
  have h₁ : φ y = pen (pieceMap c A w q) := by
    have hW : vertexInPrefix a w := hw
    exact ite_eq_left hW
  rw [h₀,h₁,Real.dist_eq] at hRaw
  have hNonneg : 0 ≤ pen (pieceMap c A u z)+pen (pieceMap c A w q) :=
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  rw [show -pen (pieceMap c A u z)-pen (pieceMap c A w q) =
    -(pen (pieceMap c A u z)+pen (pieceMap c A w q)) by ring, abs_neg,abs_of_nonneg hNonneg] at hRaw
  exact hRaw

end WP.V5.Brownian.BC
