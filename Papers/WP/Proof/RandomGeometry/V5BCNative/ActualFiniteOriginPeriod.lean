import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginSubtreeMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginFrameTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOriginFoldWord

/-! The actual primitive origin cycle has exactly the sum of the original
horocycle arc widths as its raw horizontal period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead CyclicReroot WP.V5.Brownian.BC.Geometry
open WP.V5.Local

theorem finite_origin_subtree_across_seam
    (A B C E W : PSL2) (b c s : ℝ)
    (h₀ : A⁻¹ * C = originHorizontalTranslation (-c))
    (h₁ : B⁻¹ * E = originHorizontalTranslation b)
    (hW : C⁻¹ * W * E = originHorizontalTranslation (-(s - c))) :
    A⁻¹ * W * B = originHorizontalTranslation (-(s+b)) := by
  have he : E⁻¹ * B = originHorizontalTranslation (-b) := by
    rw [originHorizontalTranslation_neg,←h₁,mul_inv_rev,inv_inv]
  calc
    A⁻¹ * W * B = (A⁻¹ * C) * (C⁻¹ * W * E) * (E⁻¹ * B) := by group
    _ = _ := by
      rw [h₀,hW,he,←originHorizontalTranslation_add,←originHorizontalTranslation_add]
      congr 1
      ring

private theorem finite_origin_shift_comp (A B C W₁ W₂ : PSL2) (b c : ℝ)
    (h₁ : A⁻¹ * W₁ * B = originHorizontalTranslation b)
    (h₂ : B⁻¹ * W₂ * C = originHorizontalTranslation c) :
    A⁻¹ * (W₁ * W₂) * C = originHorizontalTranslation (b + c) := by
  calc
    A⁻¹ * (W₁ * W₂) * C = (A⁻¹ * W₁ * B) * (B⁻¹ * W₂ * C) := by group
    _ = _ := by rw [h₁,h₂,originHorizontalTranslation_add]

variable (t : StrictFiniteTree 0) [Fintype (Vertex (.inl t.val))]
  (D : DevelopingAtlas (.inl t.val))

/-- The original signed side cycle visits the terminal leaves from left
to right. The free word is indexed by the addresses of the original shape. -/
def actualFiniteOrderedLeafWord : Shape → List Bool → FreeGroup (Option (List Bool))
  | .nil, p => FreeGroup.of (some p)
  | .node _ l r, p =>
    actualFiniteOrderedLeafWord l (p ++ [false]) * actualFiniteOrderedLeafWord r (p ++ [true])

private theorem finite_origin_subtree_ordered_period (T : AngleTree) (p : List Bool) (a : ℝ)
    (hp : ValidAddress (.inl t.val) p) (hTrace : trace (.inl t.val) p = some (.finite T, a)) :
    let v := addressVertex (.inl t.val) p hp
    ∃ w : FreeGroup (OpeningFoldIndex t.val), openingTargetExponent t.val w = 1 ∧
      (finiteRawOriginCornerFrame D v 1)⁻¹ * openingFoldHom D 0 w *
          finiteRawOriginCornerFrame D v 0 =
        originHorizontalTranslation (-(finiteRawOriginSubtreeMass t.val p -
          finiteRawOriginCornerWidth v 1)) ∧
      FreeGroup.map (fun b : OpeningFoldIndex t.val => b.val.val) w =
        actualFiniteOrderedLeafWord (eraseAngles T) p := by
  induction T generalizing p a with
  | nil =>
    intro v
    have hLeaf : IsLeaf (.inl t.val) v := by
      simp [IsLeaf,vertexAngles,v,addressVertex,hTrace,nodeAngles]
    let b : OpeningFoldIndex t.val := ⟨v,hLeaf⟩
    have hNot : b.val ≠ rootVertex (.inl t.val) := by
      intro he
      exact Option.some_ne_none _ (congrArg Subtype.val he)
    refine ⟨FreeGroup.of b,by simp [openingTargetExponent,hNot],?_,?_⟩
    swap
    · change FreeGroup.map _ (FreeGroup.of b) = FreeGroup.of (some p)
      rw [FreeGroup.map.of]
      rfl
    rw [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator_zero,
      finite_raw_origin_subtree_mass_leaf t.val p hp hLeaf,finite_raw_origin_leaf_sum t.val v hLeaf]
    have he : finiteRawOriginCornerWidth v 0 + finiteRawOriginCornerWidth v 1 -
        finiteRawOriginCornerWidth v 1 = finiteRawOriginCornerWidth v 0 := by ring
    rw [he]
    exact finiteRawOriginCornerFrame_leaf t D v hLeaf
  | node ab L R ihL ihR =>
    intro v
    have hL : trace (.inl t.val) (p++[false]) =
        some (.finite L,a+leftLabelIncrement ab.1 ab.2) := by
      simp [FirstCut.trace_append_one,hTrace,nextState]
    have hR : trace (.inl t.val) (p++[true]) =
        some (.finite R,a+rightLabelIncrement ab.1 ab.2) := by
      simp [FirstCut.trace_append_one,hTrace,nextState]
    have hpL : ValidAddress (.inl t.val) (p++[false]) := by simp [ValidAddress,hL]
    have hpR : ValidAddress (.inl t.val) (p++[true]) := by simp [ValidAddress,hR]
    let vL := addressVertex (.inl t.val) (p++[false]) hpL
    let vR := addressVertex (.inl t.val) (p++[true]) hpR
    have heL : Paired (.inl t.val) v 1 vL 0 :=
      Or.inl ⟨rfl,p++[false],rfl,Or.inr ⟨p,false,rfl,rfl,rfl⟩⟩
    have heR : Paired (.inl t.val) v 2 vR 0 :=
      Or.inl ⟨rfl,p++[true],rfl,Or.inr ⟨p,true,rfl,rfl,rfl⟩⟩
    obtain ⟨wL,hχL,hWL,hOrderL⟩ := ihL (p++[false]) _ hpL hL
    obtain ⟨wR,hχR,hWR,hOrderR⟩ := ihR (p++[true]) _ hpR hR
    obtain ⟨hL₀,hL₁⟩ := finiteRawOriginCornerFrame_seam t D v vL 1 0 heL
    obtain ⟨hR₀,hR₁⟩ := finiteRawOriginCornerFrame_seam t D v vR 2 0 heR
    have hl := finite_origin_subtree_across_seam _ _ _ _ _
      (finiteRawOriginCornerWidth v 2) (finiteRawOriginCornerWidth vL 1)
      (finiteRawOriginSubtreeMass t.val (p++[false])) hL₀ hL₁ hWL
    have hr : (finiteRawOriginCornerFrame D v 2)⁻¹ * openingFoldHom D 0 wR *
        finiteRawOriginCornerFrame D v 0 =
        originHorizontalTranslation (-(finiteRawOriginSubtreeMass t.val (p++[true]) +
          finiteRawOriginCornerWidth v 0)) :=
      finite_origin_subtree_across_seam _ _ _ _ _ _ _ _ hR₀ hR₁ hWR
    have hh := finite_origin_shift_comp _ _ _ _ _ _ _ hl hr
    have hCubic : ¬IsLeaf (.inl t.val) v := by
      simp [IsLeaf,vertexAngles,v,addressVertex,hTrace,nodeAngles]
    have he : -(finiteRawOriginSubtreeMass t.val (p++[false]) +
        finiteRawOriginCornerWidth v 2) +
        -(finiteRawOriginSubtreeMass t.val (p++[true]) + finiteRawOriginCornerWidth v 0) =
        -(finiteRawOriginSubtreeMass t.val p - finiteRawOriginCornerWidth v 1) := by
      rw [finite_raw_origin_subtree_mass_split t.val p v rfl,finite_raw_origin_cubic_sum t v hCubic]
      ring
    refine ⟨wL*wR,by simp only [map_mul,hχL,hχR,mul_one],?_,?_⟩
    · rw [map_mul,←he]
      exact hh
    · rw [map_mul,hOrderL,hOrderR]
      rfl

theorem finite_origin_subtree_period (T : AngleTree) (p : List Bool) (a : ℝ)
    (hp : ValidAddress (.inl t.val) p) (hTrace : trace (.inl t.val) p = some (.finite T, a)) :
    let v := addressVertex (.inl t.val) p hp
    ∃ w : FreeGroup (OpeningFoldIndex t.val), openingTargetExponent t.val w = 1 ∧
      (finiteRawOriginCornerFrame D v 1)⁻¹ * openingFoldHom D 0 w *
          finiteRawOriginCornerFrame D v 0 =
        originHorizontalTranslation (-(finiteRawOriginSubtreeMass t.val p -
          finiteRawOriginCornerWidth v 1)) := by
  obtain ⟨w,hTarget,hPeriod,_⟩ := finite_origin_subtree_ordered_period t D T p a hp hTrace
  exact ⟨w,hTarget,hPeriod⟩

/-- One original side cycle is primitive by its root-fold exponent, fixes
the original developed origin, and translates by exactly the total raw
origin width in the decorated incoming corner frame. -/
theorem actual_finite_origin_exact_ordered_period :
    ∃ w : FreeGroup (OpeningFoldIndex t.val),
      Multiplicative.toAdd (openingTargetExponent t.val w) = 1 ∧
      (finiteRawOriginCornerFrame D (rootVertex (.inl t.val)) 0)⁻¹ * openingFoldHom D 0 w *
          finiteRawOriginCornerFrame D (rootVertex (.inl t.val)) 0 =
        originHorizontalTranslation (-finiteOriginScale t.val) ∧
      FreeGroup.map (fun b : OpeningFoldIndex t.val => b.val.val) w =
        actualFiniteOrderedLeafWord t.val.1 [] * FreeGroup.of none := by
  let r := rootVertex (.inl t.val)
  let T := decode t.val.1 t.val.2
  have hTrace : trace (.inl t.val) [] = some (.finite T,0) := rfl
  have hp : ValidAddress (.inl t.val) [] := by simp [ValidAddress,hTrace]
  let v := addressVertex (.inl t.val) [] hp
  have he : Paired (.inl t.val) r 0 v 0 := Or.inl ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨w,hχ,hW,hOrder⟩ := finite_origin_subtree_ordered_period t D T [] 0 hp hTrace
  obtain ⟨h₀,h₁⟩ := finiteRawOriginCornerFrame_seam t D r v 0 0 he
  have hReturn := finite_origin_subtree_across_seam _ _ _ _ _
    (finiteRawOriginCornerWidth r 1) (finiteRawOriginCornerWidth v 1)
    (finiteRawOriginSubtreeMass t.val []) h₀ h₁ hW
  have hr : IsLeaf (.inl t.val) r := rfl
  let b : OpeningFoldIndex t.val := ⟨r,hr⟩
  have hLeaf := finiteRawOriginCornerFrame_leaf t D r hr
  have hB : openingFoldHom D 0 (FreeGroup.of b) = foldGenerator D r := by
    rw [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator_zero]
  refine ⟨w * FreeGroup.of b,?_,?_,?_⟩
  · rw [map_mul,hχ,one_mul]
    simp [openingTargetExponent,b,r]
  · rw [map_mul,hB]
    have hShift := finite_origin_shift_comp _ _ _ _ _ _ _ hReturn hLeaf
    have he : -(finiteRawOriginSubtreeMass t.val [] + finiteRawOriginCornerWidth r 1) +
        -finiteRawOriginCornerWidth r 0 = -finiteOriginScale t.val := by
      rw [finite_origin_scale_eq_root_add_subtree,
        finite_raw_origin_leaf_sum t.val (rootVertex (.inl t.val)) hr]
      dsimp only [r]
      ring
    exact hShift.trans (congrArg originHorizontalTranslation he)
  · rw [map_mul,hOrder,FreeGroup.map.of]
    simp only [T,eraseAngles_decode]
    rfl

/-- The original marked curve has exactly the total physical origin period
in the genuine incoming corner frame. -/
theorem actual_finite_origin_exact_period :
    ∃ w : FreeGroup (OpeningFoldIndex t.val),
      Multiplicative.toAdd (openingTargetExponent t.val w) = 1 ∧
      (finiteRawOriginCornerFrame D (rootVertex (.inl t.val)) 0)⁻¹ * openingFoldHom D 0 w *
          finiteRawOriginCornerFrame D (rootVertex (.inl t.val)) 0 =
        originHorizontalTranslation (-finiteOriginScale t.val) := by
  obtain ⟨w,hTarget,hPeriod,_⟩ := actual_finite_origin_exact_ordered_period t D
  exact ⟨w,hTarget,hPeriod⟩

omit [Fintype (Vertex (.inl t.val))]

/-- A shape-address fold word carries one actual developed ideal origin frame to another
up to the actual horizontal translation in the target frame. -/
def ActualFiniteOriginFrameAddressWord (A B : PSL2) (W : FreeGroup (Option (List Bool))) : Prop :=
  ∃ (w : FreeGroup (OpeningFoldIndex t.val)) (r : ℝ),
    FreeGroup.map (fun b : OpeningFoldIndex t.val => b.val.val) w = W ∧
    B⁻¹ * openingFoldHom D 0 w * A = originHorizontalTranslation r

local notation "Reach" => ActualFiniteOriginFrameAddressWord t D
local notation "Frame" => finiteRawOriginCornerFrame D
local notation "root" => rootVertex (Sum.inl t.val)

private theorem origin_frame_word_trans (A B C : PSL2) (W U : FreeGroup (Option (List Bool)))
    (hW : Reach A B W) (hU : Reach B C U) : Reach A C (U * W) := by
  obtain ⟨w,r,hw,hW⟩ := hW
  obtain ⟨u,s,hu,hU⟩ := hU
  refine ⟨u * w,s + r,by rw [map_mul,hu,hw],?_⟩
  rw [map_mul]
  exact finite_origin_shift_comp _ _ _ _ _ _ _ hU hW

private theorem origin_frame_word_across_seam (A B C : PSL2) (W : FreeGroup (Option (List Bool)))
    (r : ℝ) (hBC : B⁻¹ * C = originHorizontalTranslation r) (hW : Reach A B W) :
    Reach A C W := by
  have hInv : C⁻¹ * B = originHorizontalTranslation (-r) := by
    rw [originHorizontalTranslation_neg,←hBC,mul_inv_rev,inv_inv]
  have hOne : Reach B C 1 := by
    refine ⟨1,-r,map_one _,?_⟩
    rw [map_one,mul_one,hInv]
  simpa only [one_mul] using origin_frame_word_trans t D A B C W 1 hW hOne

/-- The exact shape-address word used to pass from a cubic tile's origin
corner zero to its origin corner two. -/
def actualFiniteShapeOriginRightWord (s : Shape) (p : List Bool) : FreeGroup (Option (List Bool)) :=
  actualFiniteOrderedLeafWord ((shapeAfter s (p ++ [true])).getD .nil) (p ++ [true])

/-- The two incoming origin-corner words are computed in the original fixed
shape alphabet. Every step only uses the actual right-subtree fold word. -/
def actualFiniteShapeOriginCornerPair (s : Shape) (p : List Bool) :
    FreeGroup (Option (List Bool)) × FreeGroup (Option (List Bool)) :=
  List.reverseRecOn p (FreeGroup.of none,1) (fun q b w =>
    let u := actualFiniteShapeOriginRightWord s q * w.1
    if b then (w.1,u) else (u,w.2))

/-- The fixed original origin-coordinate corner word, with the artificial
root at address none. Only corners at the origin use this word. -/
def actualFiniteShapeOriginCornerAddressWord (s : Shape) (p : Option (List Bool))
    (j : Fin 3) : FreeGroup (Option (List Bool)) :=
  match p with
  | none => if j = 0 then 1 else FreeGroup.of none
  | some q =>
    let w := actualFiniteShapeOriginCornerPair s q
    if j = 0 then w.1 else if j = 1 then w.2
      else actualFiniteShapeOriginRightWord s q * w.1

private theorem finite_origin_cubic_right_trace (p : List Bool) (hp : ValidAddress (.inl t.val) p)
    (h : ¬IsLeaf (.inl t.val) (addressVertex (.inl t.val) p hp)) :
    ∃ (T : AngleTree) (a : ℝ), trace (.inl t.val) (p ++ [true]) = some (.finite T, a) := by
  cases hP : trace (.inl t.val) p with
  | none => simp [ValidAddress,hP] at hp
  | some z =>
    obtain ⟨T,hT⟩ := trace_finite t.val p z hP
    have h' : trace (.inl t.val) p = some (.finite T, z.2) := by
      rw [hP]
      exact congrArg some (Prod.ext hT rfl)
    cases T with
    | nil => exact (h (by simp [IsLeaf,vertexAngles,addressVertex,h',nodeAngles])).elim
    | node ab L R =>
      exact ⟨R,z.2 + rightLabelIncrement ab.1 ab.2,
        by simp [FirstCut.trace_append_one,h',nextState]⟩

private theorem finite_origin_right_word_across_corner (p : List Bool)
    (hp : ValidAddress (.inl t.val) p) (T : AngleTree) (a : ℝ)
    (hR : trace (.inl t.val) (p ++ [true]) = some (.finite T, a)) :
    let v := addressVertex (.inl t.val) p hp
    Reach (Frame v 0) (Frame v 2) (actualFiniteShapeOriginRightWord t.val.1 p) := by
  intro v
  let q := p ++ [true]
  have hq : ValidAddress (.inl t.val) q := by simp [ValidAddress,q,hR]
  let u := addressVertex (.inl t.val) q hq
  have hPair : Paired (.inl t.val) v 2 u 0 :=
    Or.inl ⟨rfl,q,rfl,Or.inr ⟨p,true,rfl,rfl,rfl⟩⟩
  obtain ⟨w,_,hPeriod,hWord⟩ := finite_origin_subtree_ordered_period t D T q a hq hR
  obtain ⟨h₀,h₁⟩ := finiteRawOriginCornerFrame_seam t D v u 2 0 hPair
  have hShift := finite_origin_subtree_across_seam _ _ _ _ _
    (finiteRawOriginCornerWidth v 0) (finiteRawOriginCornerWidth u 1)
    (finiteRawOriginSubtreeMass t.val q) h₀ h₁ hPeriod
  have hShape : shapeAfter t.val.1 q = some (eraseAngles T) := by
    rw [←trace_shape,hR]
    rfl
  refine ⟨w,_,?_,hShift⟩
  simpa only [actualFiniteShapeOriginRightWord,←show q = p ++ [true] from rfl,hShape,
    Option.getD_some] using hWord

private theorem finite_origin_root_corner_words :
    Reach (Frame root 0) (Frame root 0) 1 ∧
      Reach (Frame root 0) (Frame root 1) (FreeGroup.of none) := by
  constructor
  · refine ⟨1,0,map_one _,?_⟩
    rw [map_one,mul_one,inv_mul_cancel,originHorizontalTranslation_zero]
  · let b : OpeningFoldIndex t.val := ⟨root,rfl⟩
    refine ⟨FreeGroup.of b,-rawOriginCornerWidth (vertexLambdas (.inl t.val) root) 0,?_,?_⟩
    · rw [FreeGroup.map.of]
      rfl
    · rw [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator_zero]
      exact finiteRawOriginCornerFrame_leaf t D root rfl

private theorem finite_origin_pair_corners (p : List Bool) (hp : ValidAddress (.inl t.val) p) :
    let v := addressVertex (.inl t.val) p hp
    let w := actualFiniteShapeOriginCornerPair t.val.1 p
    Reach (Frame root 0) (Frame v 0) w.1 ∧ Reach (Frame root 0) (Frame v 1) w.2 := by
  induction p using List.reverseRecOn with
  | nil =>
    intro v w
    have hPair : Paired (.inl t.val) root 0 v 0 :=
      Or.inl ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    obtain ⟨h₀,h₁⟩ := finiteRawOriginCornerFrame_seam t D root v 0 0 hPair
    obtain ⟨hR₀,hR₁⟩ := finite_origin_root_corner_words t D
    have h0 := origin_frame_word_across_seam t D _ _ _ _ _ h₁ hR₁
    have h1 := origin_frame_word_across_seam t D _ _ _ _ _ h₀ hR₀
    simpa [w,actualFiniteShapeOriginCornerPair] using And.intro h0 h1
  | append_singleton p b ih =>
    intro u w
    have hTrace : ∃ (T : AngleTree) (a : ℝ), trace (.inl t.val) p = some (.finite T, a) := by
      cases hP : trace (.inl t.val) p with
      | none => simp [ValidAddress,FirstCut.trace_append_one,hP] at hp
      | some z =>
        obtain ⟨T,hT⟩ := trace_finite t.val p z hP
        exact ⟨T,z.2,congrArg some (Prod.ext hT rfl)⟩
    obtain ⟨T,a,hT⟩ := hTrace
    have hv : ValidAddress (.inl t.val) p := by simp [ValidAddress,hT]
    let v := addressVertex (.inl t.val) p hv
    let C := actualFiniteShapeOriginCornerPair t.val.1 p
    have hCubic : ¬IsLeaf (.inl t.val) v := by
      cases T with
      | nil => simp [ValidAddress,FirstCut.trace_append_one,hT,nextState] at hp
      | node ab L R => simp [IsLeaf,vertexAngles,v,addressVertex,hT,nodeAngles]
    obtain ⟨R,r,hR⟩ := finite_origin_cubic_right_trace t p hv hCubic
    obtain ⟨hA₀,hA₁⟩ := ih hv
    have hU := finite_origin_right_word_across_corner t D p hv R r hR
    have hA₂ : Reach (Frame root 0) (Frame v 2)
        (actualFiniteShapeOriginRightWord t.val.1 p * C.1) :=
      origin_frame_word_trans t D _ _ _ _ _ hA₀ hU
    have hPair : Paired (.inl t.val) v (if b then 2 else 1) u 0 :=
      Or.inl ⟨rfl,p++[b],rfl,Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩
    obtain ⟨h₀,h₁⟩ := finiteRawOriginCornerFrame_seam t D v u (if b then 2 else 1) 0 hPair
    cases b
    · have h0 := origin_frame_word_across_seam t D _ _ _ _ _ h₁ hA₂
      have h1 := origin_frame_word_across_seam t D _ _ _ _ _ h₀ hA₁
      simpa [w,actualFiniteShapeOriginCornerPair,C] using And.intro h0 h1
    · have h0 := origin_frame_word_across_seam t D _ _ _ _ _ h₁ hA₀
      have h1 := origin_frame_word_across_seam t D _ _ _ _ _ h₀ hA₂
      simpa [w,actualFiniteShapeOriginCornerPair,C] using And.intro h0 h1

/-- Every literal corner decorated at the original cusp has one fixed
address word. This word carries the actual original cusp frame to that
corner for all strict angle choices of the same unlabelled shape. -/
theorem actual_finite_origin_corner_address_word
    (v : Vertex (.inl t.val)) (j : Fin 3) (hj : j ≠ 2 ∨ ¬IsLeaf (.inl t.val) v) :
    Reach (Frame root 0) (Frame v j)
      (actualFiniteShapeOriginCornerAddressWord t.val.1 v.val j) := by
  cases hV : v.val with
  | none =>
    have hRoot : v = root := Subtype.ext hV
    subst v
    have hj' : j ≠ 2 := hj.resolve_right (fun h => h rfl)
    obtain ⟨h₀,h₁⟩ := finite_origin_root_corner_words t D
    fin_cases j
    · exact h₀
    · exact h₁
    · exact (hj' rfl).elim
  | some p =>
    have hp : ValidAddress (.inl t.val) p := by simpa only [hV] using v.property
    let u := addressVertex (.inl t.val) p hp
    have he : v = u := Subtype.ext hV
    subst v
    obtain ⟨h₀,h₁⟩ := finite_origin_pair_corners t D p hp
    fin_cases j
    · exact h₀
    · exact h₁
    · have hC := hj.resolve_left (fun h => h rfl)
      obtain ⟨T,a,hR⟩ := finite_origin_cubic_right_trace t p hp hC
      have hU := finite_origin_right_word_across_corner t D p hp T a hR
      exact origin_frame_word_trans t D _ _ _ _ _ h₀ hU

end WP.V5.Brownian.BC.FiniteForestGeometry
