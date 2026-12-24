import Papers.WP.Proof.Local.CutTree.TreeActionHolonomy
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-! A tree action with two actual vertex orbits and a single edge orbit
has the amalgam extension determined by the shared edge subgroup. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

namespace WP.V5.Local.CutTree

open Set SimpleGraph MulAction

universe u v w
variable {V : Type u} {K : Type v} {Γ : Type w} [Group K] [Group Γ]
  [MulAction Γ V] {T : SimpleGraph V}

/-- Extend two actual component homomorphisms which agree on the
genuine common edge, by transport along the original dual tree. -/
theorem tree_action_two_vertex_amalgam_extension
    (hT : T.IsTree) (hAct : ∀ g : Γ, ∀ x y : V, T.Adj x y → T.Adj (g • x) (g • y))
    (a b : V) (hab : T.Adj a b)
    (hVertex : ∀ x : V, (∃ g : Γ, g • a = x) ∨ (∃ g : Γ, g • b = x))
    (hSeparate : ∀ g : Γ, g • a ≠ b)
    (hEdge : ∀ x y, T.Adj x y → orbitDirectedEdge (Γ := Γ) a b x y ∨ orbitDirectedEdge (Γ := Γ) a b y x)
    (f : stabilizer Γ a →* K) (g : stabilizer Γ b →* K)
    (hGlue : ∀ (d : Γ) (hd : d • a = a) (he : d • b = b), f ⟨d,hd⟩ = g ⟨d,he⟩) :
    ∃ F : Γ →* K, (∀ d : stabilizer Γ a, F d.val = f d) ∧
      ∀ d : stabilizer Γ b, F d.val = g d := by
  classical
  let Left (x : V) : Prop := ∃ d : Γ, d • a = x
  have hLa : Left a := ⟨1,one_smul _ _⟩
  have hLb : ¬ Left b := fun ⟨d,hd⟩ => hSeparate d hd
  have hAction (d : Γ) (x : V) : Left (d • x) ↔ Left x := by
    constructor
    · rintro ⟨e,he⟩
      exact ⟨d⁻¹*e,by rw [mul_smul,he,inv_smul_smul]⟩
    · rintro ⟨e,he⟩
      exact ⟨d*e,by rw [mul_smul,he]⟩
  let base (x : V) := if Left x then a else b
  have hBaseAct (d : Γ) (x : V) : base (d • x) = base x := by simp only [base,hAction]
  have hBaseA : base a = a := by simp only [base,ite_eq_left hLa]
  have hBaseB : base b = b := by simp only [base,ite_eq_right hLb]
  have hRepExists (x : V) : ∃ d : Γ, d • base x = x := by
    by_cases hx : Left x
    · simpa only [base,ite_eq_left hx] using hx
    · simpa only [base,ite_eq_right hx] using (hVertex x).resolve_left hx
  let rep (x : V) : Γ := if x = a then 1 else if x = b then 1 else (hRepExists x).choose
  have hRep (x : V) : rep x • base x = x := by
    dsimp only [rep]
    split_ifs with ha hb
    · rw [ha,hBaseA,one_smul]
    · rw [hb,hBaseB,one_smul]
    · exact (hRepExists x).choose_spec
  have hRepA : rep a = 1 := by simp only [rep,ite_true]
  have hRepB : rep b = 1 := by simp only [rep,ite_eq_right hab.ne',ite_true]
  let eval (x : V) (d : Γ) : K :=
    if h : d • base x = base x then
      if hx : Left x then f ⟨d,by simpa only [mem_stabilizer_iff,base,ite_eq_left hx] using h⟩
      else g ⟨d,by simpa only [mem_stabilizer_iff,base,ite_eq_right hx] using h⟩
    else 1
  have hEvalA (x : V) (hx : Left x) (d : Γ) (hd : d • base x = base x) :
      eval x d = f ⟨d,by simpa only [mem_stabilizer_iff,base,ite_eq_left hx] using hd⟩ := by
    simp only [eval,dite_eq_left hd,dite_eq_left hx]
  have hEvalB (x : V) (hx : ¬Left x) (d : Γ) (hd : d • base x = base x) :
      eval x d = g ⟨d,by simpa only [mem_stabilizer_iff,base,ite_eq_right hx] using hd⟩ := by
    simp only [eval,dite_eq_left hd,dite_eq_right hx]
  have hEval1 (x : V) : eval x 1 = 1 := by
    by_cases hx : Left x
    · rw [hEvalA _ hx 1 (one_smul _ _)]
      exact map_one f
    · rw [hEvalB _ hx 1 (one_smul _ _)]
      exact map_one g
  have hEvalMul (x : V) (d e : Γ) (hd : d • base x = base x) (he : e • base x = base x) :
      eval x (d*e) = eval x d * eval x e := by
    have hde : (d*e) • base x = base x := by rw [mul_smul,he,hd]
    by_cases hx : Left x
    · rw [hEvalA _ hx _ hde,hEvalA _ hx _ hd,hEvalA _ hx _ he]
      exact map_mul f
        ⟨d,by simpa only [mem_stabilizer_iff,base,ite_eq_left hx] using hd⟩
        ⟨e,by simpa only [mem_stabilizer_iff,base,ite_eq_left hx] using he⟩
    · rw [hEvalB _ hx _ hde,hEvalB _ hx _ hd,hEvalB _ hx _ he]
      exact map_mul g
        ⟨d,by simpa only [mem_stabilizer_iff,base,ite_eq_right hx] using hd⟩
        ⟨e,by simpa only [mem_stabilizer_iff,base,ite_eq_right hx] using he⟩
  have hEvalAct (x : V) (d q : Γ) (hq : q • base x = base x) :
      eval (d • x) q = eval x q := by
    have hq' : q • base (d • x) = base (d • x) := by rwa [hBaseAct]
    by_cases hx : Left x
    · rw [hEvalA _ ((hAction d x).mpr hx) _ hq',hEvalA _ hx _ hq]
    · rw [hEvalB _ (fun h => hx ((hAction d x).mp h)) _ hq',hEvalB _ hx _ hq]
  let visit (x : V) (d : Γ) : K := eval x ((rep x)⁻¹*d)
  have hVisitFix (x : V) (d : Γ) (hd : d • base x = x) :
      ((rep x)⁻¹*d) • base x = base x := by
    rw [mul_smul,hd]
    calc
      _ = (rep x)⁻¹ • (rep x • base x) := congrArg (fun y : V => (rep x)⁻¹ • y) (hRep x).symm
      _ = base x := inv_smul_smul _ _
  let C (d : Γ) (x : V) : K := visit (d • x) (d*rep x)
  have hCUnit (x : V) : C 1 x = 1 := by
    dsimp only [C,visit]
    rw [one_smul,one_mul,inv_mul_cancel,hEval1]
  have hCMul (d e : Γ) (x : V) : C (d*e) x = C d (e • x) * C e x := by
    let q := (rep (e • x))⁻¹*(e*rep x)
    have hq : q • base (e • x) = base (e • x) :=
      hVisitFix (e • x) (e*rep x) (by rw [mul_smul,hBaseAct,hRep])
    have hq' : q • base (d • (e • x)) = base (d • (e • x)) := hBaseAct d (e • x) ▸ hq
    have hd := hVisitFix (d • (e • x)) (d*rep (e • x)) (by rw [mul_smul,hBaseAct,hRep])
    dsimp only [C,visit]
    rw [mul_smul, show (rep (d • (e • x)))⁻¹*((d*e)*rep x) =
      ((rep (d • (e • x)))⁻¹*(d*rep (e • x)))*q by dsimp only [q]; group,
      hEvalMul _ _ _ hd hq', hEvalAct (e • x) d q hq]
  have hVisitAct (d e : Γ) (x : V) (hx : e • base x = x) :
      visit (d • x) (d*e) = C d x * visit x e := by
    let q := (rep x)⁻¹*e
    have hq : q • base x = base x := hVisitFix x e hx
    have hq' : q • base (d • x) = base (d • x) := hBaseAct d x ▸ hq
    have hd := hVisitFix (d • x) (d*rep x) (by rw [mul_smul,hBaseAct,hRep])
    dsimp only [C,visit]
    rw [show (rep (d • x))⁻¹*(d*e) = ((rep (d • x))⁻¹*(d*rep x))*q by dsimp only [q]; group,
      hEvalMul _ _ _ hd hq',hEvalAct x d q hq]
  let Dir := orbitDirectedEdge (Γ := Γ) a b
  have hTypes (x y : V) (d : Γ) (hx : d • a = x) (hy : d • b = y) : Left x ∧ ¬Left y := by
    refine ⟨⟨d,hx⟩,?_⟩
    rintro ⟨e,he⟩
    apply hSeparate (d⁻¹*e)
    rw [mul_smul,he,←hy,inv_smul_smul]
  have hNot (x y : V) (h : Dir x y) : ¬ Dir y x := fun ⟨d,hy,hx⟩ => by
    obtain ⟨e,hx',hy'⟩ := h
    exact (hTypes x y e hx' hy').2 (hTypes y x d hy hx).1
  let comp (x y : V) (d : Γ) : K := visit x d * (visit y d)⁻¹
  have hComp (x y : V) (d e : Γ) (hx : d • a = x) (hy : d • b = y)
      (hx' : e • a = x) (hy' : e • b = y) : comp x y e = comp x y d := by
    have hX := (hTypes x y d hx hy).1
    have hY := (hTypes x y d hx hy).2
    let q := d⁻¹*e
    have hqA : q • a = a := by change (d⁻¹*e) • a = a; rw [mul_smul,hx',←hx,inv_smul_smul]
    have hqB : q • b = b := by change (d⁻¹*e) • b = b; rw [mul_smul,hy',←hy,inv_smul_smul]
    have hq₀ : q • base x = base x := by simpa only [base,ite_eq_left hX] using hqA
    have hq₁ : q • base y = base y := by simpa only [base,ite_eq_right hY] using hqB
    have hd₀ := hVisitFix x d (by simpa only [base,ite_eq_left hX] using hx)
    have hd₁ := hVisitFix y d (by simpa only [base,ite_eq_right hY] using hy)
    dsimp only [comp,visit]
    rw [show (rep x)⁻¹*e = ((rep x)⁻¹*d)*q by dsimp only [q]; group,
      show (rep y)⁻¹*e = ((rep y)⁻¹*d)*q by dsimp only [q]; group,
      hEvalMul _ _ _ hd₀ hq₀,hEvalMul _ _ _ hd₁ hq₁]
    have hh : eval x q = eval y q := by
      rw [hEvalA _ hX _ hq₀,hEvalB _ hY _ hq₁]
      exact hGlue q hqA hqB
    rw [hh]
    group
  have hCov (d : Γ) (x y : V) (e : Γ) (hx : e • a = x) (hy : e • b = y) :
      comp (d • x) (d • y) (d*e) = C d x * comp x y e * (C d y)⁻¹ := by
    have hX : e • base x = x := by simpa only [base,ite_eq_left (hTypes x y e hx hy).1] using hx
    have hY : e • base y = y := by simpa only [base,ite_eq_right (hTypes x y e hx hy).2] using hy
    dsimp only [comp]
    rw [hVisitAct d e x hX,hVisitAct d e y hY]
    group
  let w (x y : V) : K := if h : Dir x y then
    comp x y h.choose
    else if h : Dir y x then (comp y x h.choose)⁻¹ else 1
  have hForward (x y : V) (d : Γ) (hx : d • a = x) (hy : d • b = y) :
      w x y = comp x y d := by
    have hh : Dir x y := ⟨d,hx,hy⟩
    dsimp only [w]
    rw [dite_eq_left hh]
    exact hComp x y d hh.choose hx hy hh.choose_spec.1 hh.choose_spec.2
  have hBackward (x y : V) (d : Γ) (hx : d • a = x) (hy : d • b = y) :
      w y x = (comp x y d)⁻¹ := by
    have hh : Dir x y := ⟨d,hx,hy⟩
    dsimp only [w]
    rw [dite_eq_right (hNot x y hh),dite_eq_left hh]
    exact congrArg Inv.inv (hComp x y d hh.choose hx hy hh.choose_spec.1 hh.choose_spec.2)
  have hAnti (x y : V) (he : T.Adj x y) : w y x = (w x y)⁻¹ := by
    obtain ⟨d,hx,hy⟩ | ⟨d,hy,hx⟩ := hEdge x y he
    · rw [hForward x y d hx hy,hBackward x y d hx hy]
    · rw [hForward y x d hy hx,hBackward y x d hy hx,inv_inv]
  have hEquiv (d : Γ) (x y : V) (he : T.Adj x y) :
      w (d • x) (d • y) = C d x*w x y*(C d y)⁻¹ := by
    obtain ⟨e,hx,hy⟩ | ⟨e,hy,hx⟩ := hEdge x y he
    · rw [hForward x y e hx hy,hForward _ _ (d*e) (by rw [mul_smul,hx]) (by rw [mul_smul,hy]),
        hCov d x y e hx hy]
    · rw [hBackward y x e hy hx,hBackward _ _ (d*e) (by rw [mul_smul,hy]) (by rw [mul_smul,hx]),
        hCov d y x e hy hx]
      group
  let F := treeActionHolonomy hT hAct w hAnti C hCUnit hCMul hEquiv a
  have hValA (d : stabilizer Γ a) : C d.val a = f d := by
    have hd : d.val • a = a := d.property
    dsimp only [C,visit]
    rw [hd,hRepA,inv_one,one_mul,mul_one,hEvalA _ hLa _ (by rwa [hBaseA])]
  have hValB (d : stabilizer Γ b) : C d.val b = g d := by
    have hd : d.val • b = b := d.property
    dsimp only [C,visit]
    rw [hd,hRepB,inv_one,one_mul,mul_one,hEvalB _ hLb _ (by rwa [hBaseB])]
  have hWeight : w a b = 1 := by
    rw [hForward a b 1 (one_smul _ _) (one_smul _ _)]
    dsimp only [comp,visit]
    rw [hRepA,hRepB,inv_one,one_mul,hEval1,hEval1,inv_one,mul_one]
  have hPab : treePathProduct hT w a b = 1 := (treePathProduct_adj hT w hAnti hab).trans hWeight
  have hPba : treePathProduct hT w b a = 1 := by
    rw [treePathProduct_adj hT w hAnti hab.symm,hAnti a b hab,hWeight,inv_one]
  refine ⟨F,fun d => ?_,fun d => ?_⟩
  · exact (treeActionHolonomy_of_fixed hT hAct w hAnti C hCUnit hCMul hEquiv a d.val d.property).trans (hValA d)
  · have hd : d.val • b = b := d.property
    rw [show F d.val = treePathProduct hT w a (d.val • a) * C d.val a from rfl,
      treePathProduct_trans hT w hAnti a b (d.val • a),hPab,one_mul]
    let G : T →g T := ⟨fun x => d.val • x,fun h => hAct d.val _ _ h⟩
    have hG := treePathProduct_map hT w hAnti G (C d.val) (hEquiv d.val) b a
    change treePathProduct hT w (d.val • b) (d.val • a) =
      C d.val b * treePathProduct hT w b a * (C d.val a)⁻¹ at hG
    rw [hd,hPba] at hG
    rw [hG,hValB,mul_one,inv_mul_cancel_right]

#print axioms tree_action_two_vertex_amalgam_extension

end WP.V5.Local.CutTree
