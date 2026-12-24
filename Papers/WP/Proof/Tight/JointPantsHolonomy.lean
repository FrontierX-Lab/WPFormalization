import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceLabelledMeridians
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceTripleAssembly
import Papers.WP.Proof.Local.CutTree.Classical
import Papers.WP.Proof.Local.CutTree.TreeActionHolonomy
/-! Glue prescribed conjugacy classes on all chambers of a cut. Edge groups
are cyclic and no group element reverses an edge. The target group is arbitrary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.PantsHolonomy

open MulAction WP.V5.Local.CutTree

variable {Γ V K ι : Type*} [Group Γ] [Group K] [MulAction Γ V]

lemma representatives (Γ V : Type*) [Group Γ] [MulAction Γ V] :
    ∃ (b : V → V) (r : V → Γ), (∀ g : Γ, ∀ x, b (g • x) = b x) ∧
      ∀ x, r x • b x = x := by
  let q (x : V) := Quotient.mk (orbitRel Γ V) x
  let b (x : V) := (q x).out
  have h (x : V) : ∃ g : Γ, g • b x = x :=
    mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact (q x).out_eq.symm))
  choose r hr using h
  refine ⟨b, r, ?_, hr⟩
  intro g x
  have he : q (g • x) = q x :=
    Quotient.sound (orbitRel_apply.mpr (mem_orbit x g))
  exact congrArg Quotient.out he

def LocalData (a : ι → Γ) (v : ι → K) (x : V) : Prop :=
  ∃ f : stabilizer Γ x →* K, ∀ i (d : Γ) (hd : (d * a i * d⁻¹) • x = x),
    IsConj (f ⟨d * a i * d⁻¹, hd⟩) (v i)

lemma cocycle (a : ι → Γ) (v : ι → K) (hf : ∀ x : V, LocalData a v x) :
    ∃ c : Γ → V → K, (∀ x, c 1 x = 1) ∧
      (∀ g h x, c (g * h) x = c g (h • x) * c h x) ∧
      ∀ i (d : Γ) x, (d * a i * d⁻¹) • x = x → IsConj (c (d * a i * d⁻¹) x) (v i) := by
  classical
  unfold LocalData at hf
  choose f h using hf
  obtain ⟨b, r, hb, hr⟩ := representatives Γ V
  let eval (x : V) (g : Γ) : K :=
    if hg : g • x = x then f x ⟨g, hg⟩ else 1
  have eval_eq (x : V) (g : Γ) (hg : g • x = x) : eval x g = f x ⟨g, hg⟩ :=
    dite_eq_left hg
  let e (g : Γ) (x : V) := (r (g • x))⁻¹ * g * r x
  have he (g : Γ) (x : V) : e g x • b x = b x := by
    unfold e
    rw [mul_smul, hr, mul_smul, inv_smul_eq_iff, ← hb g x, hr]
  let c (g : Γ) (x : V) := eval (b x) (e g x)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x
    have h₁ : e 1 x = 1 := by simp [e]
    change eval (b x) (e 1 x) = 1
    rw [h₁, eval_eq _ _ (one_smul _ _)]
    exact map_one (f (b x))
  · intro g t x
    have h₁ : e g (t • x) • b x = b x := by simpa only [hb] using he g (t • x)
    have h₂ : e (g * t) x = e g (t • x) * e t x := by unfold e; rw [mul_smul]; group
    dsimp only [c]
    rw [hb t x, eval_eq _ _ (he _ _), eval_eq _ _ h₁, eval_eq _ _ (he _ _), ← map_mul]
    exact congrArg (f (b x)) (Subtype.ext h₂)
  intro i d x hd
  have h₁ : e (d * a i * d⁻¹) x = (r x)⁻¹ * d * a i * ((r x)⁻¹ * d)⁻¹ := by
    unfold e
    rw [hd]
    group
  have h₂ := he (d * a i * d⁻¹) x
  dsimp only [c]
  rw [h₁] at h₂ ⊢
  rw [eval_eq _ _ h₂]
  exact h (b x) i _ h₂

lemma equivariant_section {X Y : Type*} [MulAction Γ X] (P : X → Prop)
    (hp : ∀ g : Γ, ∀ x, P (g • x) ↔ P x) (r : Γ → X → Y → Y)
    (hm : ∀ g h x y, r (g * h) x y = r g (h • x) (r h x y))
    (hs : ∀ x, ∃ y, P x → ∀ d : Γ, d • x = x → r d x y = y) :
    ∃ f : X → Y, ∀ g x, P x → f (g • x) = r g x (f x) := by
  choose s h using hs
  obtain ⟨b, t, hb, ht⟩ := representatives Γ X
  refine ⟨fun x => r (t x) (b x) (s (b x)), ?_⟩
  intro g x hx
  have h₀ : P (b x) := (hp (t x) _).mp ((ht x).symm ▸ hx)
  let d := (t (g • x))⁻¹ * g * t x
  have hd : d • b x = b x := by
    unfold d
    rw [mul_smul, ht, mul_smul, inv_smul_eq_iff, ← hb g x, ht]
  have he : g * t x = t (g • x) * d := by unfold d; group
  dsimp only
  rw [hb g x, ← show r (g * t x) (b x) (s (b x)) =
    r g x (r (t x) (b x) (s (b x))) by rw [hm, ht], he, hm, h _ h₀ d hd, hd]

variable {T : SimpleGraph V}

lemma orient (T : SimpleGraph V) (hn : ∀ g : Γ, ∀ x y, T.Adj x y →
    ¬ (g • x = y ∧ g • y = x)) :
    ∃ d : V → V → Prop, (∀ x y, T.Adj x y → (d x y ↔ ¬ d y x)) ∧
      ∀ g : Γ, ∀ x y, d (g • x) (g • y) ↔ d x y := by
  let q (x y : V) := orbit Γ (x, y)
  let d (x y : V) := WellOrderingRel (q x y) (q y x)
  refine ⟨d, ?_, ?_⟩
  · intro x y h
    have hne : q x y ≠ q y x := by
      intro he
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbit_eq_iff.mp he.symm)
      exact hn g x y h ⟨congrArg Prod.fst hg, congrArg Prod.snd hg⟩
    refine ⟨fun hxy => asymm (r := WellOrderingRel) hxy, fun h₀ => ?_⟩
    by_contra h₁
    exact hne (Std.Trichotomous.trichotomous (r := WellOrderingRel) _ _ h₁ h₀)
  intro g x y
  simp only [d, q, ← Prod.smul_mk, orbit_smul]

lemma edge_maps (c : Γ → V → K) (hm : ∀ g h x, c (g * h) x = c g (h • x) * c h x)
    (ha : ∀ g : Γ, ∀ x y, T.Adj (g • x) (g • y) ↔ T.Adj x y)
    (hn : ∀ g : Γ, ∀ x y, T.Adj x y → ¬ (g • x = y ∧ g • y = x))
    (hfix : ∀ x y, T.Adj x y → ∃ w : K, ∀ g : Γ, g • x = x → g • y = y →
      c g x * w * (c g y)⁻¹ = w) :
    ∃ w : V → V → K, (∀ x y, T.Adj x y → w y x = (w x y)⁻¹) ∧
      ∀ g x y, T.Adj x y → w (g • x) (g • y) = c g x * w x y * (c g y)⁻¹ := by
  classical
  let P (z : V × V) := T.Adj z.1 z.2
  let r (g : Γ) (z : V × V) (w : K) := c g z.1 * w * (c g z.2)⁻¹
  have hr (g h : Γ) (z : V × V) (w : K) : r (g * h) z w = r g (h • z) (r h z w) := by
    simp only [r, hm, Prod.smul_fst, Prod.smul_snd]
    group
  have hf (z : V × V) : ∃ w, P z → ∀ g : Γ, g • z = z → r g z w = w := by
    by_cases h : P z
    · obtain ⟨w, hw⟩ := hfix z.1 z.2 h
      exact ⟨w, fun _ g hg => hw g (congrArg Prod.fst hg) (congrArg Prod.snd hg)⟩
    exact ⟨1, fun h' => (h h').elim⟩
  obtain ⟨e, he⟩ := equivariant_section P (fun g z => ha g z.1 z.2) r hr hf
  obtain ⟨d, hd, hg⟩ := orient T hn
  refine ⟨fun x y => if d x y then e (x, y) else (e (y, x))⁻¹, ?_, ?_⟩
  · intro x y h
    by_cases h' : d y x <;> simp [hd x y h, h']
  intro g x y h
  have h₁ := he g (x, y) h
  have h₂ := he g (y, x) h.symm
  simp only [Prod.smul_mk, r] at h₁ h₂
  by_cases h' : d x y <;> simp [hg, h', h₁, h₂, mul_assoc]

def fixedHom (c : Γ → V → K) (hu : ∀ x, c 1 x = 1)
    (hm : ∀ g h x, c (g * h) x = c g (h • x) * c h x) (x : V) : stabilizer Γ x →* K where
  toFun g := c g.val x
  map_one' := hu x
  map_mul' g h := by
    change c (g.val * h.val) x = _
    rw [hm, show h.val • x = x from h.property]

lemma compatible (c : Γ → V → K) (hu : ∀ x, c 1 x = 1)
    (hm : ∀ g h x, c (g * h) x = c g (h • x) * c h x) {x y : V} (g : Γ)
    (he : stabilizer Γ x ⊓ stabilizer Γ y = Subgroup.zpowers g)
    (hh : IsConj (c g y) (c g x)) :
    ∃ w : K, ∀ d : Γ, d • x = x → d • y = y → c d x * w * (c d y)⁻¹ = w := by
  obtain ⟨w, hw⟩ := isConj_iff.mp hh
  have hg : g ∈ stabilizer Γ x ⊓ stabilizer Γ y := he.symm ▸ Subgroup.mem_zpowers g
  refine ⟨w, ?_⟩
  intro d hx hy
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (show d ∈ Subgroup.zpowers g by
    rw [← he]; exact ⟨hx, hy⟩)
  have hpow (z : V) (hz : g ∈ stabilizer Γ z) : c (g ^ n) z = c g z ^ n :=
    map_zpow (fixedHom c hu hm z) ⟨g, hz⟩ n
  rw [hpow _ hg.1, hpow _ hg.2, ← hw, conj_zpow]
  group

theorem extend (hT : T.IsTree)
    (ha : ∀ g : Γ, ∀ x y, T.Adj (g • x) (g • y) ↔ T.Adj x y)
    (hn : ∀ g : Γ, ∀ x y, T.Adj x y → ¬ (g • x = y ∧ g • y = x))
    (a : ι → Γ) (v : ι → K)
    (he : ∀ x y, T.Adj x y → ∃ i, ∃ d : Γ,
      stabilizer Γ x ⊓ stabilizer Γ y = Subgroup.zpowers (d * a i * d⁻¹))
    (hf : ∀ x : V, LocalData a v x) :
    ∃ F : Γ →* K, ∀ i, ∀ x : V, a i • x = x → IsConj (F (a i)) (v i) := by
  obtain ⟨c, hu, hm, hv⟩ := cocycle a v hf
  have hh (x y : V) (h : T.Adj x y) :
      ∃ w : K, ∀ g : Γ, g • x = x → g • y = y → c g x * w * (c g y)⁻¹ = w := by
    obtain ⟨i, d, hd⟩ := he x y h
    have hg : d * a i * d⁻¹ ∈ stabilizer Γ x ⊓ stabilizer Γ y := by
      rw [hd]
      exact Subgroup.mem_zpowers _
    exact compatible c hu hm _ hd ((hv i d y hg.2).trans (hv i d x hg.1).symm)
  obtain ⟨w, hw, hw'⟩ := edge_maps c hm ha hn hh
  obtain ⟨o⟩ := hT.connected.nonempty
  let H (g : Γ) (x y : V) := (ha g x y).mpr
  let F := treeActionHolonomy hT H w hw c hu hm hw' o
  refine ⟨F, ?_⟩
  intro i x hx
  have hx' := hv i 1 x (by simpa using hx)
  simp only [one_mul, inv_one, mul_one] at hx'
  let g := a i
  let D : T →g T := ⟨fun z => g • z, fun h => H g _ _ h⟩
  have h₀ : treePathProduct hT w (g • o) x =
      c g o * treePathProduct hT w o x * (c g x)⁻¹ := by
    have h := treePathProduct_map hT w hw D (c g) (hw' g) o x
    change treePathProduct hT w (g • o) (g • x) = _ at h
    rwa [show g • x = x from hx] at h
  have h₁ := treePathProduct_trans hT w hw o (g • o) x
  rw [h₀] at h₁
  apply IsConj.trans _ hx'
  apply IsConj.symm
  refine isConj_iff.mpr ⟨treePathProduct hT w o x, ?_⟩
  change treePathProduct hT w o x * c g x * (treePathProduct hT w o x)⁻¹ =
    treePathProduct hT w o (g • o) * c g o
  conv_lhs => lhs; lhs; rw [h₁]
  group

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

theorem extend_cut (R : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis R)
    (hs : IsSimpleCut R cut) (a : ι → Deck R) (v : ι → K)
    (hc : ∀ i, ∃ j, a j = (cut i).deck)
    (hf : ∀ x : Vertex R cut, LocalData a v x) :
    ∃ F : Deck R →* K, ∀ i, ∀ x : Vertex R cut, a i • x = x → IsConj (F (a i)) (v i) := by
  obtain ⟨hT, ha, hn, he, _⟩ := CutTree.Classical.dual_cut_tree R cut hs
  refine extend hT ha hn a v ?_ hf
  intro x y h
  obtain ⟨i, d, hi⟩ := he x y h
  obtain ⟨j, hj⟩ := hc i
  exact ⟨j, d, hj.symm ▸ hi⟩

open WP.V5.Local.FN WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Spectral.Classical

abbrev D3 := DihedralGroup 3

def turn : D3 := DihedralGroup.r 1

def code (p : Prop) : D3 := by classical exact if p then 1 else turn

lemma turn_ne : turn ≠ 1 := by decide

lemma turn_inv : IsConj turn⁻¹ turn :=
  isConj_iff.mpr ⟨DihedralGroup.sr 0, by decide⟩

lemma code_true {p : Prop} (h : p) : code p = 1 := by simp [code, h]

lemma code_false {p : Prop} (h : ¬p) : code p = turn := by simp [code, h]

lemma code_eq_one (p : Prop) : code p = 1 ↔ p := by
  by_cases h : p
  · rw [code_true h]; simp [h]
  rw [code_false h]; simp [h, turn_ne]

lemma code_inv (p : Prop) : IsConj (code p)⁻¹ (code p) := by
  by_cases h : p
  · rw [code_true h, inv_one]
  rw [code_false h]
  exact turn_inv

lemma reverse {p : Prop} (u : D3) (h : IsConj u (code p)) : IsConj u⁻¹ (code p) := by
  obtain ⟨x, hx⟩ := isConj_iff.mp h
  exact IsConj.trans (isConj_iff.mpr ⟨x, by rw [← hx]; group⟩) (code_inv p)

lemma label_value {Γ : SurfaceGroup} (f : Deck Γ →* D3) {a b : Deck Γ} {p : Prop}
    (hab : pslConjugateOrInverse a b) (h : IsConj (f b) (code p)) :
    IsConj (f a) (code p) := by
  obtain ⟨d, hd|hd⟩ := hab
  · apply IsConj.trans _ h
    exact isConj_iff.mpr ⟨f d, by rw [hd, map_mul, map_mul, map_inv]⟩
  apply IsConj.trans _ (reverse _ h)
  exact isConj_iff.mpr ⟨f d, by rw [hd, map_mul, map_mul, map_inv, map_inv]; group⟩

def Valid {α : Type*} (kill : α → Prop) : Prop :=
  ∀ i j, i ≠ j → kill i → kill j → ∀ k, kill k

lemma assignments (kill : Fin 3 → Prop) (h : Valid kill) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ a b : D3, IsConj a (code (kill i)) ∧ IsConj b (code (kill j)) ∧
      IsConj (a * b)⁻¹ (code (kill k)) := by
  by_cases hi : kill i
  · rw [code_true hi]
    have he : kill k = kill j := propext ⟨fun hk => h i k hik hi hk j, fun hj => h i j hij hi hj k⟩
    exact ⟨1, code (kill j), IsConj.refl _, IsConj.refl _, by rw [one_mul, he]; exact code_inv _⟩
  rw [code_false hi]
  by_cases hj : kill j
  · have hk : ¬kill k := fun hk => hi (h j k hjk hj hk i)
    rw [code_true hj, code_false hk]
    exact ⟨turn, 1, IsConj.refl _, IsConj.refl _, by rw [mul_one]; exact turn_inv⟩
  rw [code_false hj]
  by_cases hk : kill k
  · rw [code_true hk]
    exact ⟨turn, turn⁻¹, IsConj.refl _, turn_inv, by rw [mul_inv_cancel, inv_one]⟩
  rw [code_false hk]
  exact ⟨turn, turn, IsConj.refl _, IsConj.refl _, by
    rw [show (turn * turn)⁻¹ = turn by decide]⟩

theorem trinion (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (D : ReferencePants R P 0) (kill : Fin 3 → Prop) (h : Valid kill) :
    ∃ f : Deck R.val →* D3, ∀ i, IsConj (f (P.generator i)) (code (kill i)) := by
  obtain ⟨E, i, j, hij, hi, hj⟩ := reference_labelled_meridians R P D
  obtain ⟨b, hb, k, hik, hjk, hk⟩ :=
    reference_original_product_from_labelled_meridians R P E i j hi hj
  obtain ⟨x, y, hx, hy, hz⟩ := assignments kill h i j k hij hik hjk
  have hF : ∃ f : Deck R.val →* D3, f (E pantsInteriorLeftMeridian) = x ∧ f b = y := by
    rcases hb with h'|h'
    · obtain ⟨f, hf, hg⟩ := exists_pantsInterior_hom_on_meridians x y
      exact ⟨f.comp E.symm.toMonoidHom, by simp [hf], by simp [h', hg]⟩
    obtain ⟨f, hf, hg⟩ := exists_pantsInterior_hom_on_meridians x y⁻¹
    exact ⟨f.comp E.symm.toMonoidHom, by simp [hf], by simp [h', hg]⟩
  obtain ⟨f, hf, hg⟩ := hF
  refine ⟨f, ?_⟩
  intro d
  rcases (show d = i ∨ d = j ∨ d = k by omega) with rfl|rfl|rfl
  · exact label_value f hi (hf.symm ▸ hx)
  · apply label_value f hj
    rcases hb with h'|h'
    · rw [← h', hg]
      exact hy
    rw [show E pantsInteriorRightMeridian = b⁻¹ by rw [h', inv_inv], map_inv, hg]
    exact reverse _ hy
  apply label_value f hk
  rwa [map_inv, map_mul, hf, hg]

lemma local_translate (a : ι → Γ) (v : ι → K) {x : V} (h : LocalData a v x) (g : Γ) :
    LocalData a v (g • x) := by
  obtain ⟨f, hf⟩ := h
  let e : stabilizer Γ (g • x) →* stabilizer Γ x :=
    { toFun := fun t => ⟨g⁻¹ * t.val * g, by
        have he : t.val • (g • x) = g • x := t.property
        rw [mem_stabilizer_iff, mul_smul, mul_smul, he, inv_smul_smul]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun t u => Subtype.ext (by simp; group) }
  refine ⟨f.comp e, ?_⟩
  intro i d hd
  have ht : (g⁻¹ * d * a i * (g⁻¹ * d)⁻¹) • x = x := by
    rw [show g⁻¹ * d * a i * (g⁻¹ * d)⁻¹ = g⁻¹ * (d * a i * d⁻¹) * g by group]
    rw [mul_smul, mul_smul, hd, inv_smul_smul]
  have he : e ⟨d * a i * d⁻¹, hd⟩ = ⟨g⁻¹ * d * a i * (g⁻¹ * d)⁻¹, ht⟩ := by
    apply Subtype.ext
    change g⁻¹ * (d * a i * d⁻¹) * g = _
    group
  rw [MonoidHom.comp_apply, he]
  exact hf i _ ht

open WP.V5.Local.BorderedSource

lemma local_trinion {R : SurfaceGroup} [MulAction (Deck R) V]
    (a : ι → Deck R) (ha : ∀ i j, pslConjugateOrInverse (a i) (a j) → i = j)
    (kill : ι → Prop) (x : V) (S : CofiniteSurfaceGroup) (P : PeripheralSystem S.val 3)
    (D : ReferencePants S P 0) (J : Deck S.val ≃* stabilizer (Deck R) x)
    (u : Fin 3 → ι) (hu : ∀ i, pslConjugateOrInverse (a (u i)) (J (P.generator i)).val)
    (hv : Valid (kill ∘ u))
    (hc : ∀ i (d : Deck R) (hd : (d * a i * d⁻¹) • x = x),
      ∃ j, pslConjugateOrInverse (P.generator j) (J.symm ⟨d * a i * d⁻¹, hd⟩)) :
    LocalData a (code ∘ kill) x := by
  obtain ⟨f, hf⟩ := trinion S P D _ hv
  refine ⟨f.comp J.symm.toMonoidHom, ?_⟩
  intro i d hd
  let b : stabilizer (Deck R) x := ⟨d * a i * d⁻¹, hd⟩
  obtain ⟨j, hj⟩ := hc i d hd
  have h₁ : pslConjugateOrInverse (J (P.generator j)).val b.val := by
    obtain ⟨q, hq|hq⟩ := hj
    · refine ⟨(J q).val, Or.inl ?_⟩
      exact congrArg Subtype.val (show b = J q * J (P.generator j) * (J q)⁻¹ by
        rw [← map_inv, ← map_mul, ← map_mul, ← hq]
        exact (J.apply_symm_apply b).symm)
    refine ⟨(J q).val, Or.inr ?_⟩
    exact congrArg Subtype.val (show b = J q * (J (P.generator j))⁻¹ * (J q)⁻¹ by
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← hq]
      exact (J.apply_symm_apply b).symm)
  have h₂ : pslConjugateOrInverse (a i) b.val := ⟨d, Or.inl rfl⟩
  have he := ha i (u j) (pslConjugateOrInverse_equivalence.trans h₂
    (pslConjugateOrInverse_equivalence.symm (pslConjugateOrInverse_equivalence.trans (hu j) h₁)))
  change IsConj (f (J.symm b)) (code (kill i))
  rw [he]
  exact label_value f (pslConjugateOrInverse_equivalence.symm hj) (hf j)

end WP.V5.GenuineChildCut.PantsHolonomy
end
