import Papers.WP.Proof.Local.CutTree.TreeActionHolonomy

/-! The true cut tree gives the same deck transport for either order of
physical changes supported on disjoint original wall families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.CutTree

open SimpleGraph

universe u v
variable {V : Type u} {K : Type v} [Group K] {T : SimpleGraph V}

private theorem treeWalkProduct_change_weights
    (w w' : V → V → K) (c : V → K)
    (h : ∀ a b, T.Adj a b → w' a b = c a * w a b * (c b)⁻¹)
    {a b : V} (p : T.Walk a b) :
    treeWalkProduct w' p = c a * treeWalkProduct w p * (c b)⁻¹ := by
  induction p with
  | nil => simp
  | @cons a b d e p ih =>
    rw [treeWalkProduct_cons,treeWalkProduct_cons,h a b e,ih]
    group

/-- Reframing a true directed-edge weight changes its transport by
exactly the two frames at the path's endpoints. -/
theorem treePathProduct_change_weights (hT : T.IsTree)
    (w w' : V → V → K) (hw : ∀ a b, T.Adj a b → w b a = (w a b)⁻¹)
    (hw' : ∀ a b, T.Adj a b → w' b a = (w' a b)⁻¹)
    (c : V → K) (h : ∀ a b, T.Adj a b → w' a b = c a * w a b * (c b)⁻¹)
    (a b : V) : treePathProduct hT w' a b = c a * treePathProduct hT w a b * (c b)⁻¹ := by
  let p := (hT.existsUnique_path a b).exists.choose
  rw [treePathProduct_eq_walk hT w' hw' p,treeWalkProduct_change_weights w w' c h,
    treePathProduct_eq_walk hT w hw p]

/-- For two disjoint wall families, the physical transport of the
second weight uses the first placement of either incident chamber. -/
theorem disjoint_tree_transport_sequential_eq_joint (hT : T.IsTree)
    (f g : V → V → K)
    (hf : ∀ a b, T.Adj a b → f b a = (f a b)⁻¹)
    (hg : ∀ a b, T.Adj a b → g b a = (g a b)⁻¹)
    (hDisjoint : ∀ a b, T.Adj a b → f a b = 1 ∨ g a b = 1)
    (o : V) :
    let q v := treePathProduct hT f o v
    let w a b := q a * g a b * (q a)⁻¹
    (∀ a b, T.Adj a b → w b a = (w a b)⁻¹) ∧
    ∀ v, treePathProduct hT w o v * q v = treePathProduct hT (fun a b => f a b * g a b) o v := by
  intro q w
  let j (a b : V) := f a b*g a b
  have hJ (a b : V) (h : T.Adj a b) : j b a = (j a b)⁻¹ := by
    dsimp [j]
    rw [hf a b h,hg a b h]
    rcases hDisjoint a b h with h' | h' <;> simp [h']
  have hQ (a b : V) (h : T.Adj a b) : q b = q a*f a b := by
    change treePathProduct hT f o b = treePathProduct hT f o a * f a b
    rw [treePathProduct_trans hT f hf o a b,treePathProduct_adj hT f hf h]
  have hW (a b : V) (h : T.Adj a b) : w a b = q a*j a b*(q b)⁻¹ := by
    change q a*g a b*(q a)⁻¹ = q a*(f a b*g a b)*(q b)⁻¹
    rw [hQ a b h]
    rcases hDisjoint a b h with h' | h'
    · simp [h']
    · rw [h']
      group
  have hInv (a b : V) (h : T.Adj a b) : w b a = (w a b)⁻¹ := by
    rw [hW b a h.symm,hW a b h,hJ a b h]
    group
  refine ⟨hInv,fun v => ?_⟩
  rw [treePathProduct_change_weights hT j w hJ hInv q hW,
    show q o = 1 from treePathProduct_self hT f hf o,one_mul,inv_mul_cancel_right]

/-- With the physical conjugation of the inactive walls, the literal
sequential transports agree on every original deck element. -/
theorem disjoint_tree_transport_commutes (hT : T.IsTree)
    (f g : V → V → K)
    (hf : ∀ a b, T.Adj a b → f b a = (f a b)⁻¹)
    (hg : ∀ a b, T.Adj a b → g b a = (g a b)⁻¹)
    (hDisjoint : ∀ a b, T.Adj a b → f a b = 1 ∨ g a b = 1)
    (o v : V) :
    let F := treePathProduct hT f o
    let G := treePathProduct hT g o
    treePathProduct hT (fun a b => F a*g a b*(F a)⁻¹) o v * F v =
      treePathProduct hT (fun a b => G a*f a b*(G a)⁻¹) o v * G v := by
  dsimp only
  rw [(disjoint_tree_transport_sequential_eq_joint hT f g hf hg hDisjoint o).2 v,
    (disjoint_tree_transport_sequential_eq_joint hT g f hg hf
      (fun a b h => (hDisjoint a b h).symm) o).2 v]
  let j (a b : V) := f a b*g a b
  let k (a b : V) := g a b*f a b
  have h (a b : V) (hAB : T.Adj a b) : j a b = k a b := by
    rcases hDisjoint a b hAB with h | h <;> simp [j,k,h]
  have hJ (a b : V) (hab : T.Adj a b) : j b a = (j a b)⁻¹ := by
    dsimp [j]
    rw [hf a b hab,hg a b hab]
    rcases hDisjoint a b hab with h' | h' <;> simp [h']
  have hK (a b : V) (hab : T.Adj a b) : k b a = (k a b)⁻¹ := by
    rw [←h b a hab.symm,←h a b hab,hJ a b hab]
  have he (a b : V) (hAB : T.Adj a b) : k a b = (1 : K) * j a b * (1 : K)⁻¹ := by
    simpa using (h a b hAB).symm
  simpa only [one_mul,inv_one,mul_one] using
    (treePathProduct_change_weights hT j k hJ hK (fun _ => 1) he o v).symm

#print axioms treePathProduct_change_weights
#print axioms disjoint_tree_transport_sequential_eq_joint
#print axioms disjoint_tree_transport_commutes

end WP.V5.Local.CutTree
