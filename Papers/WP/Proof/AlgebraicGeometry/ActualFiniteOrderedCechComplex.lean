import Papers.WP.Proof.AlgebraicGeometry.FiniteOpenCoverCechLinearCohomology
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Order.Fin.Basic
import Mathlib.RingTheory.Flat.Basic

/-! The bounded Čech complex on the strictly increasing tuples of an
original finite open cover, with its original section modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TopologicalSpace Opposite
open AlgebraicTopology.AlternatingCofaceMapComplex

namespace WP.AlgebraicGeometry.AffineH1

variable {R : Type} [CommRing R] {X : TopCat.{0}} {m : ℕ}
    (F : TopCat.Sheaf (ModuleCat.{0} R) X) (U : Fin m → Opens X)

private abbrev intersect {n : ℕ} (s : Fin (n + 1) → Fin m) : Opens X := ⨅ j, U (s j)

private abbrev allCochains (n : ℕ) :=
  ∀ s : Fin (n + 1) → Fin m, F.obj.obj (op (intersect U s))

private abbrev orderedCochains (n : ℕ) :=
  ∀ s : {s : Fin (n + 1) → Fin m // StrictMono s}, F.obj.obj (op (intersect U s.val))

private theorem intersect_le_comp {n k : ℕ} (s : Fin (k + 1) → Fin m)
    (f : Fin (n + 1) → Fin (k + 1)) : intersect U s ≤ intersect U (s ∘ f) :=
  le_iInf fun i => iInf_le _ (f i)

private def fullMap {n k : ℕ} (f : Fin (n + 1) → Fin (k + 1)) :
    allCochains F U n →ₗ[R] allCochains F U k where
  toFun a s := F.obj.map (homOfLE (intersect_le_comp U s f)).op (a (s ∘ f))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

private def allCosimplicial : CosimplicialObject (ModuleCat.{0} R) where
  obj a := ModuleCat.of R (allCochains F U a.len)
  map φ := ModuleCat.ofHom (fullMap F U φ.toOrderHom)
  map_id a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    funext s
    change F.obj.map _ (b s) = b s
    have h : (homOfLE (intersect_le_comp U s id)).op = 𝟙 (op (intersect U s)) :=
      Subsingleton.elim _ _
    exact (congrArg (fun v => F.obj.map v (b s)) h).trans
      (ConcreteCategory.congr_hom (F.obj.map_id (op (intersect U s))) (b s))
  map_comp α β := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    funext s
    change F.obj.map _ (b (s ∘ (β.toOrderHom ∘ α.toOrderHom))) =
      F.obj.map _ (F.obj.map _ (b (s ∘ β.toOrderHom ∘ α.toOrderHom)))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact congrArg (fun h => F.obj.map h (b (s ∘ (β.toOrderHom ∘ α.toOrderHom))))
      (Subsingleton.elim _ _)

private def orderedProj (n : ℕ) : allCochains F U n →ₗ[R] orderedCochains F U n where
  toFun a s := a s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem orderedProj_surjective (n : ℕ) : Function.Surjective (orderedProj F U n) := by
  classical
  intro a
  refine ⟨fun s => if h : StrictMono s then a ⟨s,h⟩ else 0, ?_⟩
  funext s
  simp only [orderedProj, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left s.property]

private def orderedFace {n : ℕ} (j : Fin (n + 2)) :
    orderedCochains F U n →ₗ[R] orderedCochains F U (n + 1) where
  toFun a s := F.obj.map (homOfLE (intersect_le_comp U s.val j.succAbove)).op
    (a ⟨s.val ∘ j.succAbove,s.property.comp (Fin.strictMono_succAbove j)⟩)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

private def orderedDiff (n : ℕ) : orderedCochains F U n →ₗ[R] orderedCochains F U (n + 1) :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • orderedFace F U j

private theorem orderedProj_diff (n : ℕ) (x : allCochains F U n) :
    orderedDiff F U n (orderedProj F U n x) =
      orderedProj F U (n + 1) ((objD (allCosimplicial F U) n) x) := by
  funext s
  change (∑ i, (-1 : ℤ) ^ i.val • orderedFace F U i) (orderedProj F U n x) s =
    (∑ i, (-1 : ℤ) ^ i.val • (allCosimplicial F U).δ i) x s.val
  let w (i : Fin (n + 2)) := ((-1 : ℤ) ^ i.val) • (allCosimplicial F U).δ i
  let v (i : Fin (n + 2)) : allCochains F U n →ₗ[R] allCochains F U (n + 1) := (w i).hom
  have hv := ModuleCat.hom_sum w Finset.univ
  calc
    _ = (∑ i, (-1 : ℤ) ^ i.val • (orderedFace F U i (orderedProj F U n x) s)) := by
      simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply]
    _ = ∑ i, (v i x s.val) := rfl
    _ = ((∑ i, v i) x) s.val := by rw [LinearMap.sum_apply, Finset.sum_apply]
    _ = _ := congrArg (fun f : allCochains F U n →ₗ[R] allCochains F U (n + 1) =>
      f x s.val) hv.symm

private theorem orderedDiff_comp (n : ℕ) :
    (ModuleCat.ofHom (orderedDiff F U n)) ≫ ModuleCat.ofHom (orderedDiff F U (n + 1)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := orderedProj_surjective F U n x
  change orderedDiff F U (n + 1) (orderedDiff F U n (orderedProj F U n y)) = 0
  rw [orderedProj_diff, orderedProj_diff]
  have h := ConcreteCategory.congr_hom (d_squared (allCosimplicial F U) n) y
  change (objD (allCosimplicial F U) (n + 1)) ((objD (allCosimplicial F U) n) y) = 0 at h
  exact (congrArg (orderedProj F U (n + 2)) h).trans (map_zero _)

/-- The bounded complex of actual sections on strictly increasing
intersections, with the literal alternating coface differential. -/
def actualFiniteOrderedCechComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (orderedCochains F U n))
    (fun n => ModuleCat.ofHom (orderedDiff F U n)) (orderedDiff_comp F U)

/-- A cover with m opens has no ordered Čech cochains in degrees m
and above. -/
theorem actualFiniteOrderedCechComplex_bounded (n : ℕ) (hn : m ≤ n) :
    Subsingleton ((actualFiniteOrderedCechComplex F U).X n) := by
  change Subsingleton (orderedCochains F U n)
  constructor
  intro a b
  funext s
  have h := Fintype.card_le_of_injective s.val s.property.injective
  simp only [Fintype.card_fin] at h
  omega

/-- Flatness of the actual section module of every ordered intersection implies
flatness of the actual ordered cochain term. -/
theorem actualFiniteOrderedCechComplex_flat (n : ℕ)
    (h : ∀ s : Fin (n + 1) → Fin m, StrictMono s →
      Module.Flat R (F.obj.obj (op (⨅ j, U (s j))))) :
    Module.Flat R ((actualFiniteOrderedCechComplex F U).X n) := by
  classical
  change Module.Flat R (orderedCochains F U n)
  let I := {s : Fin (n + 1) → Fin m // StrictMono s}
  let : Fintype I := Fintype.ofFinite I
  let : ∀ s : I, Module.Flat R (F.obj.obj (op (intersect U s.val))) :=
    fun s => h s.val s.property
  exact Module.Flat.of_linearEquiv DFinsupp.linearEquivFunOnFintype.symm

private def singletonTuple (i : Fin m) : {s : Fin 1 → Fin m // StrictMono s} :=
  ⟨fun _ => i,fun a b h => (h.ne (Subsingleton.elim a b)).elim⟩

private def pairTuple (i j : Fin m) (h : i < j) : {s : Fin 2 → Fin m // StrictMono s} :=
  ⟨Fin.cases i (fun _ => j),by
    intro a b hab
    have ha : a = 0 := Fin.ext (by omega)
    have hb : b = 1 := Fin.ext (by omega)
    subst a
    subst b
    exact h⟩

private theorem orderedFace_apply_of_tuple_eq {n : ℕ} (j : Fin (n + 2))
    (s : {s : Fin (n + 2) → Fin m // StrictMono s})
    (t : {s : Fin (n + 1) → Fin m // StrictMono s})
    (h : s.val ∘ j.succAbove = t.val)
    (a : orderedCochains F U n) (hle : intersect U s.val ≤ intersect U t.val) :
    orderedFace F U j a s = F.obj.map (homOfLE hle).op (a t) := by
  have ht : t = ⟨s.val ∘ j.succAbove,s.property.comp (Fin.strictMono_succAbove j)⟩ :=
    Subtype.ext h.symm
  subst t
  rfl

/-- Every actual cycle in degree zero is the restriction of a section of the
original sheaf. The conclusion retains the original open for each cochain. -/
theorem exists_topSection_of_actualOrderedCechCycle (hU : iSup U = ⊤)
    (z : (actualFiniteOrderedCechComplex F U).X 0)
    (hz : (actualFiniteOrderedCechComplex F U).d 0 1 z = 0) :
    ∃ a : F.obj.obj (op ⊤), ∀ s : {s : Fin 1 → Fin m // StrictMono s},
      F.obj.map (homOfLE (show (⨅ j, U (s.val j)) ≤ ⊤ from le_top)).op a = z s := by
  change orderedCochains F U 0 at z
  have hz' : orderedDiff F U 0 z = 0 := by
    change (CochainComplex.of.d (fun n => ModuleCat.of R (orderedCochains F U n))
      (fun n => ModuleCat.ofHom (orderedDiff F U n)) 0 (0 + 1)) z = 0 at hz
    rw [CochainComplex.of_d] at hz
    exact hz
  let V (i : Fin m) := intersect U (singletonTuple i).val
  have hV (i : Fin m) : V i = U i := le_antisymm (iInf_le _ 0) (le_iInf fun _ => le_rfl)
  have hVcov : iSup V = ⊤ := (congrArg iSup (funext hV)).trans hU
  let t (i : Fin m) := z (singletonTuple i)
  have hPair (i j : Fin m) (hij : i < j) (W : Opens X) (hi : W ≤ V i) (hj : W ≤ V j) :
      F.obj.map (homOfLE hi).op (t i) = F.obj.map (homOfLE hj).op (t j) := by
    let s := pairTuple i j hij
    let S := intersect U s.val
    have h₀ : S ≤ V i := by
      rw [hV]
      exact iInf_le (fun l => U (s.val l)) 0
    have h₁ : S ≤ V j := by
      rw [hV]
      exact iInf_le (fun l => U (s.val l)) 1
    have hW : W ≤ S := by
      apply le_iInf
      intro b
      fin_cases b
      · exact (hV i ▸ hi)
      · exact (hV j ▸ hj)
    have hs₀ : s.val ∘ (0 : Fin 2).succAbove = (singletonTuple j).val := by
      funext b
      fin_cases b
      rfl
    have hs₁ : s.val ∘ (1 : Fin 2).succAbove = (singletonTuple i).val := by
      funext b
      fin_cases b
      rfl
    have hd := congrFun hz' s
    change (∑ k : Fin 2, (-1 : ℤ) ^ k.val • orderedFace F U k) z s = 0 at hd
    rw [LinearMap.sum_apply, Finset.sum_apply, Fin.sum_univ_two] at hd
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul] at hd
    have hf : orderedFace F U 0 z s - orderedFace F U 1 z s = 0 := by
      rw [sub_eq_add_neg]
      exact hd
    have he := (orderedFace_apply_of_tuple_eq F U 1 s (singletonTuple i) hs₁ z h₀).symm.trans
      ((sub_eq_zero.mp hf).symm.trans
        (orderedFace_apply_of_tuple_eq F U 0 s (singletonTuple j) hs₀ z h₁))
    let G := (forgetCoefficients (J := Opens.grothendieckTopology X)).obj F
    have hw := congrArg (abRes G hW) he
    change abRes G hW (abRes G h₀ (t i)) = abRes G hW (abRes G h₁ (t j)) at hw
    change abRes G hi (t i) = abRes G hj (t j)
    simpa only [abRes_abRes] using hw
  have hCompat : TopCat.Presheaf.IsCompatible F.obj V t := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact hPair i j h _ inf_le_left inf_le_right
    · exact congrArg (fun f => F.obj.map f (t i)) (Subsingleton.elim _ _)
    · exact (hPair j i h _ inf_le_right inf_le_left).symm
  obtain ⟨a,ha,_⟩ := TopCat.Sheaf.existsUnique_gluing' F V ⊤
    (fun _ => homOfLE le_top) hVcov.ge t hCompat
  refine ⟨a,?_⟩
  intro s
  have hs : s = singletonTuple (s.val 0) := by
    apply Subtype.ext
    funext i
    fin_cases i
    rfl
  rw [hs]
  exact ha _

/-- Evaluation of the actual bounded differential is its original alternating
sum of restrictions to the full intersection. -/
theorem actualFiniteOrderedCechComplex_d_apply (n : ℕ)
    (a : (actualFiniteOrderedCechComplex F U).X n)
    (s : {s : Fin (n + 2) → Fin m // StrictMono s}) :
    (actualFiniteOrderedCechComplex F U).d n (n + 1) a s =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        F.obj.map (homOfLE (intersect_le_comp U s.val i.succAbove)).op
          (a ⟨s.val ∘ i.succAbove,s.property.comp (Fin.strictMono_succAbove i)⟩) := by
  change (CochainComplex.of.d (fun n => ModuleCat.of R (orderedCochains F U n))
    (fun n => ModuleCat.ofHom (orderedDiff F U n)) n (n + 1)) a s = _
  rw [CochainComplex.of_d]
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • orderedFace F U i) a s = _
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply]
  rfl

/-- Actual restrictions of an original global section form its degree-zero
ordered Čech cochain. -/
def actualFiniteOrderedCech_topCochain : F.obj.obj (op ⊤) →ₗ[R]
    (actualFiniteOrderedCechComplex F U).X 0 where
  toFun a s := F.obj.map (homOfLE (show intersect U s.val ≤ ⊤ from le_top)).op a
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

/-- Restrictions of a global section are an actual zero-cycle of the complex. -/
theorem actualFiniteOrderedCech_topCochain_cycle (a : F.obj.obj (op ⊤)) :
    (actualFiniteOrderedCechComplex F U).d 0 1 (actualFiniteOrderedCech_topCochain F U a) = 0 := by
  funext s
  rw [actualFiniteOrderedCechComplex_d_apply, Fin.sum_univ_two]
  let G := (forgetCoefficients (J := Opens.grothendieckTopology X)).obj F
  change ((-1 : ℤ) ^ (0 : Fin 2).val) •
      abRes G (intersect_le_comp U s.val (0 : Fin 2).succAbove) (abRes G le_top a) +
    ((-1 : ℤ) ^ (1 : Fin 2).val) •
      abRes G (intersect_le_comp U s.val (1 : Fin 2).succAbove) (abRes G le_top a) = 0
  simp only [abRes_abRes, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul, add_neg_cancel]

/-- The actual top sections are determined by their original ordered
degree-zero cochain on a cover. -/
theorem actualFiniteOrderedCech_topCochain_injective (hU : iSup U = ⊤) :
    Function.Injective (actualFiniteOrderedCech_topCochain F U) := by
  let V (i : Fin m) := intersect U (singletonTuple i).val
  have hV (i : Fin m) : V i = U i := le_antisymm (iInf_le _ 0) (le_iInf fun _ => le_rfl)
  have hVcov : iSup V = ⊤ := (congrArg iSup (funext hV)).trans hU
  intro a b he
  apply F.eq_of_locally_eq' V ⊤ (fun _ => homOfLE le_top) hVcov.ge
  intro i
  exact congrFun he (singletonTuple i)

end WP.AlgebraicGeometry.AffineH1
