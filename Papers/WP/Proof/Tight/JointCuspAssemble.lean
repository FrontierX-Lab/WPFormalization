import Papers.WP.Proof.Tight.JointPantsHolonomy

/-! Gluing complete vertex representations up to conjugacy on a cut tree. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.GenuineChildCut.CuspAssemble

open MulAction WP.V5.Local.CutTree PantsHolonomy

variable {Γ V K ι κ : Type*} [Group Γ] [Group K] [MulAction Γ V]
  (u : κ → V) (ho : ∀ x : V, ∃ i, ∃ d : Γ, x = d • u i)
  (hu : ∀ i j (d : Γ), d • u i = u j → i = j)

include ho hu in
lemma representatives :
    ∃ (b : V → κ) (r : V → Γ), (∀ g : Γ, ∀ x, b (g • x) = b x) ∧
      (∀ x, r x • u (b x) = x) ∧ (∀ i, b (u i) = i) ∧ ∀ i, r (u i) = 1 := by
  classical
  choose b t ht using ho
  let r := fun x => if u (b x) = x then (1 : Γ) else t x
  have hi (i) : b (u i) = i := hu _ _ _ (ht (u i)).symm
  refine ⟨b, r, ?_, ?_, hi, fun i => by simp [r, hi]⟩
  · intro g x
    apply hu _ _ ((t x)⁻¹ * g⁻¹ * t (g • x))
    rw [mul_smul, ← ht, mul_smul, inv_smul_smul, inv_smul_eq_iff]
    exact ht x
  intro x
  unfold r
  split
  · simpa using ‹u (b x) = x›
  exact (ht x).symm

variable (a : ι → Γ) (v : ι → K) (f : ∀ i, stabilizer Γ (u i) →* K)
  (h : ∀ i j (d : Γ) (hd : (d * a j * d⁻¹) • u i = u i),
    IsConj (f i ⟨d * a j * d⁻¹, hd⟩) (v j))

include ho hu h in
theorem cocycle :
    ∃ c : Γ → V → K, (∀ x, c 1 x = 1) ∧
      (∀ g z x, c (g * z) x = c g (z • x) * c z x) ∧
      (∀ i (d : Γ) x, (d * a i * d⁻¹) • x = x → IsConj (c (d * a i * d⁻¹) x) (v i)) ∧
      ∀ i (g : stabilizer Γ (u i)), c g.val (u i) = f i g := by
  classical
  obtain ⟨b, r, hb, hr, hi, hr'⟩ := representatives u ho hu
  let eval (i : κ) (g : Γ) : K :=
    if hg : g • u i = u i then f i ⟨g, hg⟩ else 1
  have eval_eq (i : κ) (g : Γ) (hg : g • u i = u i) : eval i g = f i ⟨g, hg⟩ :=
    dite_eq_left hg
  let e (g : Γ) (x : V) := (r (g • x))⁻¹ * g * r x
  have he (g : Γ) (x : V) : e g x • u (b x) = u (b x) := by
    unfold e
    rw [mul_smul, hr, mul_smul, inv_smul_eq_iff, ← hb g x, hr]
  let c (g : Γ) (x : V) := eval (b x) (e g x)
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro x
    have h₁ : e 1 x = 1 := by simp [e]
    change eval (b x) (e 1 x) = 1
    rw [h₁, eval_eq _ _ (one_smul _ _)]
    exact map_one (f (b x))
  · intro g t x
    have h₁ : e g (t • x) • u (b x) = u (b x) := by simpa only [hb] using he g (t • x)
    have h₂ : e (g * t) x = e g (t • x) * e t x := by unfold e; rw [mul_smul]; group
    dsimp only [c]
    rw [hb t x, eval_eq _ _ (he _ _), eval_eq _ _ h₁, eval_eq _ _ (he _ _), ← map_mul]
    exact congrArg (f (b x)) (Subtype.ext h₂)
  · intro i d x hd
    have h₁ : e (d * a i * d⁻¹) x = (r x)⁻¹ * d * a i * ((r x)⁻¹ * d)⁻¹ := by
      unfold e
      rw [hd]
      group
    have h₂ := he (d * a i * d⁻¹) x
    dsimp only [c]
    rw [h₁] at h₂ ⊢
    rw [eval_eq _ _ h₂]
    exact h (b x) i _ h₂
  intro i g
  have hg : g.val • u i = u i := g.property
  have he' : e g.val (u i) = g.val := by simp [e, hg, hr']
  change eval (b (u i)) (e g.val (u i)) = _
  rw [hi, he', eval_eq _ _ hg]

variable {T : SimpleGraph V}

include ho hu h in
theorem extend (hT : T.IsTree)
    (ha : ∀ g : Γ, ∀ x y, T.Adj (g • x) (g • y) ↔ T.Adj x y)
    (hn : ∀ g : Γ, ∀ x y, T.Adj x y → ¬ (g • x = y ∧ g • y = x))
    (he : ∀ x y, T.Adj x y → ∃ i, ∃ d : Γ,
      stabilizer Γ x ⊓ stabilizer Γ y = Subgroup.zpowers (d * a i * d⁻¹)) :
    ∃ F : Γ →* K, ∀ i (g : stabilizer Γ (u i)), IsConj (F g.val) (f i g) := by
  obtain ⟨c, hu', hm, hv, hf⟩ := cocycle u ho hu a v f h
  have hh (x y : V) (h : T.Adj x y) :
      ∃ w : K, ∀ g : Γ, g • x = x → g • y = y → c g x * w * (c g y)⁻¹ = w := by
    obtain ⟨i, d, hd⟩ := he x y h
    have hg : d * a i * d⁻¹ ∈ stabilizer Γ x ⊓ stabilizer Γ y := by
      rw [hd]
      exact Subgroup.mem_zpowers _
    exact compatible c hu' hm _ hd ((hv i d y hg.2).trans (hv i d x hg.1).symm)
  obtain ⟨w, hw, hw'⟩ := edge_maps c hm ha hn hh
  obtain ⟨o⟩ := hT.connected.nonempty
  let H (g : Γ) (x y : V) := (ha g x y).mpr
  let F := treeActionHolonomy hT H w hw c hu' hm hw' o
  refine ⟨F, ?_⟩
  intro i b
  rw [← hf]
  let x := u i
  let g := b.val
  have hx : g • x = x := b.property
  let D : T →g T := ⟨fun z => g • z, fun h => H g _ _ h⟩
  have h₀ : treePathProduct hT w (g • o) x =
      c g o * treePathProduct hT w o x * (c g x)⁻¹ := by
    have h := treePathProduct_map hT w hw D (c g) (hw' g) o x
    change treePathProduct hT w (g • o) (g • x) = _ at h
    rwa [show g • x = x from hx] at h
  have h₁ := treePathProduct_trans hT w hw o (g • o) x
  rw [h₀] at h₁
  apply IsConj.symm
  refine isConj_iff.mpr ⟨treePathProduct hT w o x, ?_⟩
  change treePathProduct hT w o x * c g x * (treePathProduct hT w o x)⁻¹ =
    treePathProduct hT w o (g • o) * c g o
  conv_lhs => lhs; lhs; rw [h₁]
  group

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

theorem cut (R : SurfaceGroup) {m : ℕ} (Z : Fin m → PSLAxis R)
    (hs : IsSimpleCut R Z) (B : κ → Vertex R Z)
    (h₁ : ∀ x : Vertex R Z, ∃ i, ∃ d : Deck R, x = d • B i)
    (h₂ : ∀ i j (d : Deck R), d • B i = B j → i = j)
    (w : Fin m → K) (φ : ∀ i, stabilizer (Deck R) (B i) →* K)
    (hh : ∀ i j (d : Deck R) (hd : (d * (Z j).deck * d⁻¹) • B i = B i),
      IsConj (φ i ⟨d * (Z j).deck * d⁻¹, hd⟩) (w j)) :
    ∃ F : Deck R →* K, ∀ i (g : stabilizer (Deck R) (B i)), IsConj (F g.val) (φ i g) := by
  obtain ⟨hT, ha, hn, he, _⟩ := CutTree.Classical.dual_cut_tree R Z hs
  exact extend B h₁ h₂ (fun j => (Z j).deck) w φ hh hT ha hn he

end WP.V5.GenuineChildCut.CuspAssemble
end
