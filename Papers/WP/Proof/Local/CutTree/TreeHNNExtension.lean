import Papers.WP.Proof.Local.CutTree.TreeActionHolonomy
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-! A tree action with one vertex orbit and one uninverted edge orbit
has the HNN extension map determined by its genuine edge gluing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

namespace WP.V5.Local.CutTree

open Set SimpleGraph MulAction

universe u v w
variable {V : Type u} {K : Type v} {Γ : Type w} [Group K] [Group Γ]
  [MulAction Γ V] {T : SimpleGraph V}

theorem tree_action_one_vertex_HNN_extension
    (hT : T.IsTree) (hAct : ∀ g : Γ, ∀ x y : V, T.Adj x y → T.Adj (g • x) (g • y))
    (a b : V) (hab : T.Adj a b) (S : Γ) (hS : S • a = b)
    (hVertex : ∀ x : V, ∃ g : Γ, g • a = x)
    (hEdge : ∀ x y, T.Adj x y → orbitDirectedEdge (Γ := Γ) a b x y ∨ orbitDirectedEdge (Γ := Γ) a b y x)
    (hNoFlip : ¬ orbitDirectedEdge (Γ := Γ) a b b a)
    (f : stabilizer Γ a →* K) (k : K)
    (hGlue : ∀ (d : Γ) (hd : d • a = a) (he : d • b = b),
      f ⟨d,hd⟩ * k = k * f ⟨S⁻¹*d*S,by
        change (S⁻¹*d*S) • a = a
        rw [mul_smul,mul_smul,hS,he,←hS,inv_smul_smul]⟩) :
    ∃ F : Γ →* K, F S = k ∧ ∀ d : stabilizer Γ a, F d.val = f d := by
  classical
  let rep (x : V) : Γ := if x = a then 1 else if x = b then S else (hVertex x).choose
  have hRep (x : V) : rep x • a = x := by
    dsimp only [rep]
    split_ifs with hA hB
    · exact one_smul _ _ |>.trans hA.symm
    · exact hS.trans hB.symm
    · exact (hVertex x).choose_spec
  have hRepA : rep a = 1 := by simp only [rep,ite_true]
  have hRepB : rep b = S := by simp only [rep,ite_eq_right hab.ne',ite_true]
  let visit (x : V) (g : Γ) (h : g • a = x) : stabilizer Γ a :=
    ⟨(rep x)⁻¹*g,by
      change ((rep x)⁻¹*g) • a = a
      rw [mul_smul,h]
      calc
        _ = (rep x)⁻¹ • (rep x • a) := congrArg (fun y : V => (rep x)⁻¹ • y) (hRep x).symm
        _ = a := inv_smul_smul _ _⟩
  let C (g : Γ) (x : V) : stabilizer Γ a := visit (g • x) (g*rep x) (by rw [mul_smul,hRep])
  have hCUnit (x : V) : f (C 1 x) = 1 := by
    have h : C 1 x = 1 := by
      apply Subtype.ext
      change (rep (1 • x))⁻¹ * (1*rep x) = 1
      rw [one_smul,one_mul,inv_mul_cancel]
    rw [h,map_one]
  have hCMul (g h : Γ) (x : V) : f (C (g*h) x) = f (C g (h • x))*f (C h x) := by
    rw [←map_mul]
    apply congrArg f
    apply Subtype.ext
    change (rep ((g*h) • x))⁻¹*((g*h)*rep x) =
      ((rep (g • (h • x)))⁻¹*(g*rep (h • x))) * ((rep (h • x))⁻¹*(h*rep x))
    rw [mul_smul]
    group
  have hVisitAct (g h : Γ) (x : V) (hx : h • a = x) :
      visit (g • x) (g*h) (by rw [mul_smul,hx]) = C g x * visit x h hx := by
    apply Subtype.ext
    change (rep (g • x))⁻¹*(g*h) =
      ((rep (g • x))⁻¹*(g*rep x))*((rep x)⁻¹*h)
    group
  let comp (x y : V) (g : Γ) (hx : g • a = x) (hy : g • b = y) : K :=
    f (visit x g hx) * k * (f (visit y (g*S) (by rw [mul_smul,hS,hy])))⁻¹
  have hComp (x y : V) (g h : Γ) (hx : g • a = x) (hy : g • b = y)
      (hx' : h • a = x) (hy' : h • b = y) : comp x y h hx' hy' = comp x y g hx hy := by
    let d := g⁻¹*h
    have hd : d • a = a := by
      change (g⁻¹*h) • a = a
      rw [mul_smul,hx',←hx,inv_smul_smul]
    have he : d • b = b := by
      change (g⁻¹*h) • b = b
      rw [mul_smul,hy',←hy,inv_smul_smul]
    let d₀ : stabilizer Γ a := ⟨d,hd⟩
    let d₁ : stabilizer Γ a := ⟨S⁻¹*d*S,by
        change (S⁻¹*d*S) • a = a
        rw [mul_smul,mul_smul,hS,he,←hS,inv_smul_smul]⟩
    have hglue : f d₀*k = k*f d₁ := hGlue d hd he
    have hX : visit x h hx' = visit x g hx * d₀ := by
      apply Subtype.ext
      change (rep x)⁻¹*h = ((rep x)⁻¹*g)*(g⁻¹*h)
      group
    have hY : visit y (h*S) (by rw [mul_smul,hS,hy']) =
        visit y (g*S) (by rw [mul_smul,hS,hy]) * d₁ := by
      apply Subtype.ext
      change (rep y)⁻¹*(h*S) = ((rep y)⁻¹*(g*S))*(S⁻¹*(g⁻¹*h)*S)
      group
    let y₀ := visit y (g*S) (by rw [mul_smul,hS,hy])
    dsimp only [comp]
    rw [hX,hY,map_mul,map_mul,mul_inv_rev]
    calc
      _ = f (visit x g hx)*(f d₀*k)*(f d₁)⁻¹*(f y₀)⁻¹ := by
        dsimp only [y₀]
        group
      _ = _ := by
        rw [hglue]
        dsimp only [y₀]
        group
  have hCov (g : Γ) (x y : V) (h : Γ) (hx : h • a = x) (hy : h • b = y) :
      comp (g • x) (g • y) (g*h) (by rw [mul_smul,hx]) (by rw [mul_smul,hy]) =
        f (C g x) * comp x y h hx hy * (f (C g y))⁻¹ := by
    have hX := hVisitAct g h x hx
    have hY := hVisitAct g (h*S) y (by rw [mul_smul,hS,hy])
    have hY' : visit (g • y) ((g*h)*S) (by rw [mul_smul,mul_smul,hS,hy]) =
        C g y * visit y (h*S) (by rw [mul_smul,hS,hy]) := by
      simpa only [mul_assoc] using hY
    dsimp only [comp]
    rw [hX,hY',map_mul,map_mul]
    group
  let Dir := orbitDirectedEdge (Γ := Γ) a b
  have hNot (x y : V) (h : Dir x y) : ¬ Dir y x := by
    rintro ⟨g,hgA,hgB⟩
    obtain ⟨h,hhA,hhB⟩ := h
    apply hNoFlip
    refine ⟨h⁻¹*g,?_,?_⟩
    · rw [mul_smul,hgA,←hhB,inv_smul_smul]
    · rw [mul_smul,hgB,←hhA,inv_smul_smul]
  let w (x y : V) : K := if h : Dir x y then
    comp x y h.choose h.choose_spec.1 h.choose_spec.2
    else if h : Dir y x then (comp y x h.choose h.choose_spec.1 h.choose_spec.2)⁻¹ else 1
  have hForward (x y : V) (g : Γ) (hx : g • a = x) (hy : g • b = y) :
      w x y = comp x y g hx hy := by
    have hh : Dir x y := ⟨g,hx,hy⟩
    dsimp only [w]
    rw [dite_eq_left hh]
    exact hComp x y g hh.choose hx hy hh.choose_spec.1 hh.choose_spec.2
  have hBackward (x y : V) (g : Γ) (hx : g • a = x) (hy : g • b = y) :
      w y x = (comp x y g hx hy)⁻¹ := by
    have hh : Dir x y := ⟨g,hx,hy⟩
    dsimp only [w]
    rw [dite_eq_right (hNot x y hh),dite_eq_left hh]
    exact congrArg Inv.inv (hComp x y g hh.choose hx hy hh.choose_spec.1 hh.choose_spec.2)
  have hAnti (x y : V) (he : T.Adj x y) : w y x = (w x y)⁻¹ := by
    obtain ⟨g,hx,hy⟩ | ⟨g,hy,hx⟩ := hEdge x y he
    · rw [hForward x y g hx hy,hBackward x y g hx hy]
    · rw [hForward y x g hy hx,hBackward y x g hy hx,inv_inv]
  have hEquiv (g : Γ) (x y : V) (he : T.Adj x y) :
      w (g • x) (g • y) = f (C g x)*w x y*(f (C g y))⁻¹ := by
    obtain ⟨h,hx,hy⟩ | ⟨h,hy,hx⟩ := hEdge x y he
    · rw [hForward x y h hx hy,hForward _ _ (g*h) (by rw [mul_smul,hx]) (by rw [mul_smul,hy]),
        hCov g x y h hx hy]
    · rw [hBackward y x h hy hx,hBackward _ _ (g*h) (by rw [mul_smul,hy]) (by rw [mul_smul,hx]),
        hCov g y x h hy hx]
      group
  let F := treeActionHolonomy hT hAct w hAnti (fun g x => f (C g x)) hCUnit hCMul hEquiv a
  have hFS : F S = k := by
    have hSA : T.Adj a (S • a) := hS.symm ▸ hab
    rw [show F S = w a (S • a) * f (C S a) from treeActionHolonomy_of_adjacent
      hT hAct w hAnti (fun g x => f (C g x)) hCUnit hCMul hEquiv a S hSA]
    rw [hS,hForward a b 1 (one_smul _ _) (one_smul _ _)]
    have hA : visit a 1 (one_smul _ _) = 1 := by
      apply Subtype.ext
      change (rep a)⁻¹*1 = 1
      rw [hRepA,inv_one,mul_one]
    have hB : visit b (1*S) (by rw [one_mul,hS]) = 1 := by
      apply Subtype.ext
      change (rep b)⁻¹*(1*S) = 1
      rw [hRepB,one_mul,inv_mul_cancel]
    have hC : C S a = 1 := by
      apply Subtype.ext
      change (rep (S • a))⁻¹*(S*rep a) = 1
      rw [hS,hRepA,hRepB,mul_one,inv_mul_cancel]
    dsimp only [comp]
    rw [hA,hB,hC,map_one,one_mul,inv_one,mul_one,mul_one]
  have hFsub (d : stabilizer Γ a) : F d.val = f d := by
    have hd : d.val • a = a := d.property
    rw [show F d.val = f (C d.val a) from treeActionHolonomy_of_fixed
      hT hAct w hAnti (fun g x => f (C g x)) hCUnit hCMul hEquiv a d.val hd]
    apply congrArg f
    apply Subtype.ext
    change (rep (d.val • a))⁻¹*(d.val*rep a) = d.val
    rw [hd,hRepA,inv_one,one_mul,mul_one]
  exact ⟨F,hFS,hFsub⟩

#print axioms tree_action_one_vertex_HNN_extension

end WP.V5.Local.CutTree
