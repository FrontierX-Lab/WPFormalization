import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Sheaves.Flasque
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureSheafOpenRestriction

/-! Vanishing of degree-one Čech cocycles of an actual flasque sheaf
on a finite family of opens. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

universe u v
variable {X : Scheme.{u}}

/-- A Čech one-cocycle is represented on the actual pairwise intersections,
with the cocycle identity on each open contained in a triple intersection. -/
def IsOpenCoverOneCocycle {ι : Type v} (F : AdditiveSheaves X) (U : ι → X.Opens)
    (c : ∀ i j, F.obj.obj (op (U i ⊓ U j))) : Prop :=
  ∀ (i j k : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k),
    abRes F (le_inf hi hj) (c i j) + abRes F (le_inf hj hk) (c j k) =
      abRes F (le_inf hi hk) (c i k)

theorem flasque_finite_open_cover_one_cocycle_is_coboundary (F : AdditiveSheaves X)
    [TopCat.Sheaf.IsFlasque F] (n : ℕ) (U : Fin n → X.Opens)
    (c : ∀ i j, F.obj.obj (op (U i ⊓ U j))) (hc : IsOpenCoverOneCocycle F U c) :
    ∃ a : ∀ i, F.obj.obj (op (U i)),
      ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j),
        abRes F hi (a i) - abRes F hj (a j) = abRes F (le_inf hi hj) (c i j) := by
  induction n with
  | zero =>
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let U' (i : Fin n) := U i.succ
    let c' (i j : Fin n) := c i.succ j.succ
    obtain ⟨a, ha⟩ := ih U' c' (fun i j k => hc i.succ j.succ k.succ)
    let V (i : Fin n) := U 0 ⊓ U i.succ
    let S : X.Opens := iSup V
    let v (i : Fin n) := abRes F (show V i ≤ U i.succ from inf_le_right) (a i) + c 0 i.succ
    have hV : S ≤ U 0 := iSup_le (fun _ => inf_le_left)
    have hs (i j : Fin n) (W : X.Opens) (hi : W ≤ V i) (hj : W ≤ V j) :
        abRes F hi (v i) = abRes F hj (v j) := by
      let h₀ : W ≤ U 0 := hi.trans inf_le_left
      let h₁ : W ≤ U i.succ := hi.trans inf_le_right
      let h₂ : W ≤ U j.succ := hj.trans inf_le_right
      have hold := ha i j W h₁ h₂
      change abRes F h₁ (a i) - abRes F h₂ (a j) = abRes F (le_inf h₁ h₂) (c i.succ j.succ) at hold
      have ht := hc 0 i.succ j.succ W h₀ h₁ h₂
      dsimp only [v]
      rw [map_add, map_add, abRes_abRes, abRes_abRes]
      change abRes F h₁ (a i) + abRes F (le_inf h₀ h₁) (c 0 i.succ) =
        abRes F h₂ (a j) + abRes F (le_inf h₀ h₂) (c 0 j.succ)
      calc
        _ = abRes F h₂ (a j) + (abRes F (le_inf h₀ h₁) (c 0 i.succ) +
            (abRes F h₁ (a i) - abRes F h₂ (a j))) := by abel
        _ = _ := by rw [hold, ht]
    have compat : TopCat.Presheaf.IsCompatible F.obj V v := by
      intro i j
      exact hs i j _ inf_le_left inf_le_right
    obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' F V S
      (fun i => homOfLE (le_iSup V i)) le_rfl v compat
    change ∀ i, abRes F (le_iSup V i) t = v i at ht
    have epiRes : Epi (F.obj.map (homOfLE hV).op) := inferInstance
    have surjRes : Function.Surjective (abRes F hV) :=
      (AddCommGrpCat.epi_iff_surjective _).mp epiRes
    obtain ⟨a₀, ha₀⟩ := surjRes t
    have hNew (j : Fin n) (W : X.Opens) (h₀ : W ≤ U 0) (hj : W ≤ U j.succ) :
        abRes F h₀ a₀ - abRes F hj (a j) = abRes F (le_inf h₀ hj) (c 0 j.succ) := by
      have hj' : abRes F (show V j ≤ U 0 from inf_le_left) a₀ = v j := by
        rw [← ht j, ← ha₀, abRes_abRes]
      have hw := congrArg (abRes F (show W ≤ V j from le_inf h₀ hj)) hj'
      simp only [v, map_add, abRes_abRes] at hw
      rw [hw]
      abel
    have hDiag (i : Fin n.succ) (W : X.Opens) (hi : W ≤ U i) :
        abRes F (le_inf hi hi) (c i i) = 0 := by
      have he := hc i i i W hi hi hi
      exact add_left_cancel (he.trans (add_zero _).symm)
    let A : ∀ i : Fin n.succ, F.obj.obj (op (U i)) := Fin.cases a₀ a
    refine ⟨A, ?_⟩
    intro i j W
    revert j
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero =>
        intro hi hj
        change abRes F hi a₀ - abRes F hj a₀ = abRes F (le_inf hi hj) (c 0 0)
        rw [hDiag 0 W hi, sub_self]
      | succ l =>
        intro hi hj
        exact hNew l W hi hj
    | succ k =>
      intro j
      induction j using Fin.cases with
      | zero =>
        intro hi hj
        have h := hc 0 k.succ 0 W hj hi hj
        rw [hDiag 0 W hj] at h
        change abRes F hi (a k) - abRes F hj a₀ = _
        calc
          _ = -(abRes F hj a₀ - abRes F hi (a k)) := by abel
          _ = -(abRes F (le_inf hj hi) (c 0 k.succ)) :=
            congrArg Neg.neg (hNew k W hj hi)
          _ = -(abRes F (le_inf hj hi) (c 0 k.succ)) +
              (abRes F (le_inf hj hi) (c 0 k.succ) +
               abRes F (le_inf hi hj) (c k.succ 0)) := by rw [h, add_zero]
          _ = _ := by abel
      | succ l =>
        intro hi hj
        exact ha k l W hi hj

end WP.AlgebraicGeometry.AffineH1

/-! First Čech cocycles of the genuine additive sheaf control
global lifting through the original short exact sequence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1

universe u
variable {X : Scheme.{u}}

/-- A local lifting over a finite cover glues whenever the actual
kernel cocycle is a coboundary. -/
theorem global_surjective_of_finite_open_cover_coboundaries
    {F I Q : AdditiveSheaves X} (i : F ⟶ I) (p : I ⟶ Q)
    (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact)
    {n : ℕ} (U : Fin n → X.Opens) (hcover : iSup U = ⊤)
    (localLift : ∀ k, Function.Surjective (p.hom.app (op (U k))))
    (hSplit : ∀ (c : ∀ j k, F.obj.obj (op (U j ⊓ U k))), IsOpenCoverOneCocycle F U c →
      ∃ a : ∀ j, F.obj.obj (op (U j)), ∀ j k (W : X.Opens)
        (hj : W ≤ U j) (hk : W ≤ U k),
        abRes F hj (a j) - abRes F hk (a k) = abRes F (le_inf hj hk) (c j k)) :
    Function.Surjective (p.hom.app (op ⊤)) := by
  classical
  let S := ShortComplex.mk i p w
  have : Mono i := hS.mono_f
  intro q
  choose s hs using fun k => localLift k (abRes Q le_top q)
  have hz (j k : Fin n) : p.hom.app (op (U j ⊓ U k))
      (abRes I inf_le_left (s j) - abRes I inf_le_right (s k)) = 0 := by
    rw [map_sub, app_abRes, app_abRes, hs j, hs k, abRes_abRes, abRes_abRes, sub_self]
  choose c hc using fun j k => exists_kernel_section S hS (U j ⊓ U k) _ (hz j k)
  have hMap (j k : Fin n) (W : X.Opens) (hj : W ≤ U j) (hk : W ≤ U k) :
      i.hom.app (op W) (abRes F (le_inf hj hk) (c j k)) =
        abRes I hj (s j) - abRes I hk (s k) := by
    rw [app_abRes, hc j k, map_sub, abRes_abRes, abRes_abRes]
  have cocycle : IsOpenCoverOneCocycle F U c := by
    intro j k l W hj hk hl
    apply app_injective i W
    rw [map_add, hMap j k W hj hk, hMap k l W hk hl, hMap j l W hj hl]
    abel
  obtain ⟨a, ha⟩ := hSplit c cocycle
  let v (j : Fin n) := s j - i.hom.app (op (U j)) (a j)
  have hPair (j k : Fin n) (W : X.Opens) (hj : W ≤ U j) (hk : W ≤ U k) :
      abRes I hj (v j) = abRes I hk (v k) := by
    have h := congrArg (i.hom.app (op W)) (ha j k W hj hk)
    rw [map_sub, hMap j k W hj hk] at h
    dsimp only [v]
    rw [map_sub, map_sub, ← app_abRes, ← app_abRes]
    apply sub_eq_zero.mp
    calc
      _ = (abRes I hj (s j) - abRes I hk (s k)) -
          (i.hom.app (op W) (abRes F hj (a j)) - i.hom.app (op W) (abRes F hk (a k))) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  have compat : TopCat.Presheaf.IsCompatible I.obj U v :=
    fun j k => hPair j k _ inf_le_left inf_le_right
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' I U ⊤
    (fun _ => homOfLE le_top) (by rw [hcover]) v compat
  change ∀ j, abRes I le_top t = v j at ht
  have hCorrect (j : Fin n) : p.hom.app (op (U j)) (v j) = abRes Q le_top q := by
    have hzj : p.hom.app (op (U j)) (i.hom.app (op (U j)) (a j)) = 0 :=
      congrArg (fun b => b.hom.app (op (U j)) (a j)) w
    dsimp only [v]
    rw [map_sub, hs j, hzj, sub_zero]
  refine ⟨t, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext Q.property
  intro x _
  have hx : x ∈ iSup U := by rw [hcover]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  refine ⟨U j, le_top, hj, ?_⟩
  change abRes Q le_top (p.hom.app (op ⊤) t) = abRes Q le_top q
  rw [← app_abRes, ht j, hCorrect j]

/-- An actual finite affine cover with no degree-one Čech cohomology
makes the native structure-sheaf (H^1) vanish. -/
theorem subsingleton_structure_H1_of_finite_affine_cover_coboundaries
    {n : ℕ} (R : Fin n → CommRingCat.{u}) (f : ∀ j, Spec (R j) ⟶ X)
    [∀ j, IsOpenImmersion (f j)] (hcover : (⨆ j, (f j).opensRange) = ⊤)
    (hSplit : let U := fun j => (f j).opensRange
      let F := structureAb X
      ∀ (c : ∀ j k, F.obj.obj (op (U j ⊓ U k))), IsOpenCoverOneCocycle F U c →
        ∃ a : ∀ j, F.obj.obj (op (U j)), ∀ j k (W : X.Opens)
          (hj : W ≤ U j) (hk : W ≤ U k),
          abRes F hj (a j) - abRes F hk (a k) = abRes F (le_inf hj hk) (c j k)) :
    letI := structureHasExt X
    Subsingleton ((structureAb X).H 1) := by
  let := structureHasExt X
  let F := structureAb X
  let i : F ⟶ Injective.under F := Injective.ι F
  let p := cokernel.π i
  let w := cokernel.condition i
  let S := ShortComplex.mk i p w
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  apply subsingleton_H1_of_global_surjective S hS
  apply global_surjective_of_finite_open_cover_coboundaries i p w hS
    (fun j => (f j).opensRange) hcover _ hSplit
  intro j
  rw [← Scheme.Hom.image_top_eq_opensRange (f j)]
  exact WP.AlgebraicGeometry.ProjectiveH1.affineChart_surjective (f j) i p w hS

/-- Every actual kernel cocycle is represented by local lifts of a
single quotient section when the middle sheaf is flasque. -/
theorem exists_quotient_section_representing_open_cover_cocycle
    {F I Q : AdditiveSheaves X} (i : F ⟶ I) (p : I ⟶ Q)
    (w : i ≫ p = 0) [TopCat.Sheaf.IsFlasque I]
    {n : ℕ} (U : Fin n → X.Opens) (hcover : iSup U = ⊤)
    (c : ∀ j k, F.obj.obj (op (U j ⊓ U k))) (hc : IsOpenCoverOneCocycle F U c) :
    ∃ (q : Q.obj.obj (op ⊤)) (s : ∀ j, I.obj.obj (op (U j))),
      (∀ j, p.hom.app (op (U j)) (s j) = abRes Q le_top q) ∧
      ∀ j k (W : X.Opens) (hj : W ≤ U j) (hk : W ≤ U k),
        abRes I hj (s j) - abRes I hk (s k) =
          i.hom.app (op W) (abRes F (le_inf hj hk) (c j k)) := by
  let d (j k : Fin n) := i.hom.app (op (U j ⊓ U k)) (c j k)
  have hd : IsOpenCoverOneCocycle I U d := by
    intro j k l W hj hk hl
    have h := congrArg (i.hom.app (op W)) (hc j k l W hj hk hl)
    simpa only [d, ← app_abRes, map_add] using h
  obtain ⟨s, hs⟩ := flasque_finite_open_cover_one_cocycle_is_coboundary I n U d hd
  let v (j : Fin n) := p.hom.app (op (U j)) (s j)
  have compat : TopCat.Presheaf.IsCompatible Q.obj U v := by
    intro j k
    let W := U j ⊓ U k
    change abRes Q (show W ≤ U j from inf_le_left) (v j) =
      abRes Q (show W ≤ U k from inf_le_right) (v k)
    dsimp only [v]
    rw [← app_abRes, ← app_abRes]
    apply sub_eq_zero.mp
    rw [← map_sub, hs j k W inf_le_left inf_le_right, ← app_abRes]
    exact congrArg (fun h => h.hom.app (op W)
      (abRes F (le_inf inf_le_left inf_le_right) (c j k))) w
  obtain ⟨q, hq, _⟩ := TopCat.Sheaf.existsUnique_gluing' Q U ⊤
    (fun _ => homOfLE le_top) (by rw [hcover]) v compat
  refine ⟨q, s, fun j => (hq j).symm, ?_⟩
  intro j k W hj hk
  rw [hs j k W hj hk, ← app_abRes]

end WP.AlgebraicGeometry.AffineH1

/-! The additive groups of actual Čech cocycles and coboundaries, with
the original section restrictions on the specified finite open cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

universe u
variable {X : Scheme.{u}} {n : ℕ}
variable (F : AdditiveSheaves X) (U : Fin n → X.Opens)

/-- The degree-one cocycles on the actual intersections. -/
def openCoverOneCocycles : AddSubgroup (∀ j k, F.obj.obj (op (U j ⊓ U k))) where
  carrier := { c | IsOpenCoverOneCocycle F U c }
  zero_mem' := by intro j k W hj hk hl; simp
  add_mem' := by
    intro f g hf hg j k l W hj hk hl
    change IsOpenCoverOneCocycle F U f at hf
    change IsOpenCoverOneCocycle F U g at hg
    simp only [Pi.add_apply, map_add]
    calc
      _ = (abRes F (le_inf hj hk) (f j k) + abRes F (le_inf hk hl) (f k l)) +
          (abRes F (le_inf hj hk) (g j k) + abRes F (le_inf hk hl) (g k l)) := by abel
      _ = _ := by rw [hf j k l W hj hk hl, hg j k l W hj hk hl]
  neg_mem' := by
    intro f hf j k l W hj hk hl
    change IsOpenCoverOneCocycle F U f at hf
    simp only [Pi.neg_apply, map_neg, ← neg_add, hf j k l W hj hk hl]

/-- The degree-zero differential uses the literal local section differences. -/
def openCoverZeroDifferential : (∀ j, F.obj.obj (op (U j))) →+ openCoverOneCocycles F U where
  toFun a :=
    ⟨fun j k => abRes F inf_le_left (a j) - abRes F inf_le_right (a k), by
      intro j k l W hj hk hl
      simp only [map_sub, abRes_abRes]
      abel⟩
  map_zero' := by
    apply Subtype.ext
    funext j k
    simp
  map_add' a b := by
    apply Subtype.ext
    funext j k
    change abRes F inf_le_left (a j + b j) - abRes F inf_le_right (a k + b k) =
      (abRes F inf_le_left (a j) - abRes F inf_le_right (a k)) +
        (abRes F inf_le_left (b j) - abRes F inf_le_right (b k))
    simp only [map_add]
    abel

/-- The Čech group of the specified actual cover. -/
abbrev OpenCoverCechH1 := openCoverOneCocycles F U ⧸ (openCoverZeroDifferential F U).range

end WP.AlgebraicGeometry.AffineH1
