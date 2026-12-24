import Papers.WP.Proof.Tight.JointTightStack
import Mathlib.Algebra.Group.Subgroup.Basic

/-! For a tree action, quotienting by the normal closure of elliptic elements
does not create reduced loops. An element fixing a vertex modulo that
subgroup preserves the height, and two descending germs form one orbit. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.GenuineChildCut.TightKTree
open WP.V5.Local.CutTree SimpleGraph Function Set TightStack

variable {V G : Type} [Group G] [MulAction G V] {T : SimpleGraph V}
    (ht : T.IsTree) (ha : ∀ g : G, ∀ a b : V, T.Adj a b → T.Adj (g • a) (g • b))
    (S : Set G) (hf : ∀ g ∈ S, ∃ v : V, g • v = v)

local notation "N" => Subgroup.normalClosure S

def edges (x y : V) : Set (V × V) :=
  {r | ∃ g ∈ N, (g • x = r.1 ∧ g • y = r.2) ∨ (g • y = r.1 ∧ g • x = r.2)}

lemma flip (x y : V) : edges S x y = edges S y x := by
  ext r
  exact exists_congr fun _ => and_congr_right fun _ => or_comm

lemma refl (x y : V) : (x, y) ∈ edges S x y :=
  ⟨1, (N).one_mem, Or.inl ⟨one_smul G _, one_smul G _⟩⟩

lemma fixed (g : G) (hg : g ∈ N) (x y : V) :
    edges S (g • x) (g • y) = edges S x y := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨d, hd, he⟩
    exact ⟨d * g, (N).mul_mem hd hg, by simpa only [mul_smul] using he⟩
  rintro ⟨d, hd, he⟩
  exact ⟨d * g⁻¹, (N).mul_mem hd ((N).inv_mem hg),
    by simpa only [mul_smul, inv_smul_smul] using he⟩

def move (g : G) (U : Set (V × V)) : Set (V × V) :=
  {r | (g⁻¹ • r.1, g⁻¹ • r.2) ∈ U}

lemma inv (g : G) (U : Set (V × V)) : move g⁻¹ (move g U) = U := by
  ext r
  simp [move]

lemma equiv (g : G) (x y : V) : edges S (g • x) (g • y) = move g (edges S x y) := by
  apply Set.ext
  intro r
  change _ ↔ (g⁻¹ • r.1, g⁻¹ • r.2) ∈ edges S x y
  constructor
  · rintro ⟨d, hd, he⟩
    refine ⟨g⁻¹ * d * g, ?_, ?_⟩
    · simpa only [inv_inv] using Subgroup.Normal.conj_mem
        (inferInstance : (N).Normal) d hd g⁻¹
    simp only [mul_smul]
    rcases he with ⟨h, k⟩ | ⟨h, k⟩
    · exact Or.inl ⟨congrArg (g⁻¹ • ·) h, congrArg (g⁻¹ • ·) k⟩
    exact Or.inr ⟨congrArg (g⁻¹ • ·) h, congrArg (g⁻¹ • ·) k⟩
  rintro ⟨d, hd, he⟩
  refine ⟨g * d * g⁻¹, Subgroup.Normal.conj_mem inferInstance d hd g, ?_⟩
  simp only [mul_smul, inv_smul_smul]
  rcases he with ⟨h, k⟩ | ⟨h, k⟩
  · exact Or.inl ⟨(eq_inv_smul_iff.mp h), (eq_inv_smul_iff.mp k)⟩
  exact Or.inr ⟨(eq_inv_smul_iff.mp h), (eq_inv_smul_iff.mp k)⟩

def act (g : G) : T →g T := ⟨(g • ·), fun h => ha g _ _ h⟩

local notation "P" => treePathProduct ht (label (edges S))

include ha hf in
lemma kill (g : G) (hg : g ∈ N) : ∀ x y, P (g • x) y = P x y := by
  have hr := reverse (T := T) (edges S) (flip S)
  unfold Subgroup.normalClosure at hg
  refine Subgroup.closure_induction (fun d hd => ?_) ?_ (fun d k _ _ ih ik => ?_)
    (fun d _ ih => ?_) hg
  · have hm : d ∈ N := Subgroup.conjugatesOfSet_subset_normalClosure hd
    obtain ⟨u, hu, hu'⟩ := Group.mem_conjugatesOfSet_iff.mp hd
    obtain ⟨j, rfl⟩ := isConj_iff.mp hu'
    obtain ⟨v, hv⟩ := hf u hu
    let d := j * u * j⁻¹
    have hdv : d • (j • v) = j • v := by simp only [d, mul_smul, inv_smul_smul, hv]
    intro x y
    have he : P (d • x) (d • (j • v)) = P x (j • v) := by
      have he' (z w : V) (_ : T.Adj z w) : label (edges S) ((act ha d) z) ((act ha d) w) =
          1 * label (edges S) z w * (1 : Equiv.Perm (Stack (Set (V × V))))⁻¹ := by
        change step (edges S (d • z) (d • w)) = _
        rw [fixed S d hm, inv_one, one_mul, mul_one]
        rfl
      change P ((act ha d) x) ((act ha d) (j • v)) = _
      simpa only [inv_one, one_mul, mul_one] using
        treePathProduct_map ht _ hr (act ha d) (fun _ => 1) he' x (j • v)
    rw [hdv] at he
    change P (d • x) y = _
    rw [treePathProduct_trans ht _ hr (d • x) (j • v), he,
      ← treePathProduct_trans ht _ hr]
  · intro x y
    rw [one_smul]
  · intro x y
    rw [mul_smul, ih, ik]
  intro x y
  simpa only [smul_inv_smul] using (ih (d⁻¹ • x) y).symm

def height (v x : V) := (word ht (edges S) x v).length

include ha hf in
lemma stays (g : G) (hg : g ∈ N) (v x : V) : height ht S v (g • x) = height ht S v x := by
  unfold height word
  rw [kill ht ha S hf g hg]

include ha hf in
lemma preserves (g : G) (v : V) (h : ∃ d ∈ N, d • v = g • v) (x : V) :
    height ht S v (g • x) = height ht S v x := by
  obtain ⟨d, hd, he⟩ := h
  rw [← stays ht ha S hf d⁻¹ ((N).inv_mem hd) v, ← mul_smul]
  let k := d⁻¹ * g
  have hv : k • v = v := by rw [show k = d⁻¹ * g from rfl, mul_smul, ← he, inv_smul_smul]
  have hu : Injective (move k (V := V)) := LeftInverse.injective (inv k)
  have hb : word ht (edges S) (k • x) (k • v) =
      (word ht (edges S) x v).map (move k) :=
    mapped ht _ (flip S) (act ha k) (move k) hu (equiv S k) x v
  rw [hv] at hb
  unfold height
  rw [hb, List.length_map]

include ha hf in
theorem backtrack {x y z : V} (a : T.Adj x y) (b : T.Adj z y) (v : V)
    (h : height ht S v x ≤ height ht S v y) (k : height ht S v z ≤ height ht S v y) :
    ∃ d ∈ N, d • x = z ∧ d • y = y := by
  have hE := peak ht (edges S) (flip S) a b v h k
  obtain ⟨d, hd, he⟩ := hE.symm.subset (refl S z y)
  refine ⟨d, hd, ?_⟩
  rcases he with he | ⟨he, _⟩
  · exact he
  have hl : height ht S v y = height ht S v z :=
    (stays ht ha S hf d hd v y).symm.trans (congrArg (height ht S v) he)
  unfold height at hl
  rw [along ht _ (flip S) b] at hl
  unfold push at hl
  split at hl
  · next hj =>
      cases hm : word ht (edges S) y v with
      | nil => rw [hm] at hj; simp at hj
      | cons q l => rw [hm] at hl; simp at hl
  simp at hl

end WP.V5.GenuineChildCut.TightKTree
end
