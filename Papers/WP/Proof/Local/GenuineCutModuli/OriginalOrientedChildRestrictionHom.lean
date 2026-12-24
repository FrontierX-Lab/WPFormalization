import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRelativeChildOuterAction

/-! Restriction on the original oriented cut stabilizer descends all the
way from based automorphisms to the actual child mapping class group. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.GenuineChildCut

variable {R : CofiniteSurfaceGroup} {n r : ℕ} (P : PeripheralSystem R.val n)
  (a : Fin r → PSLAxis R.val) (hS : IsSimpleCut R.val a) (i₀ : Fin r)
  {S : CofiniteSurfaceGroup} {m : ℕ} (Q : PeripheralSystem S.val m)
  (M : GeometricMarkingGroup P) (N : GeometricMarkingGroup Q)
  (v : Vertex R.val a)

local notation "Γ" => R.val
local notation "H" => componentStabilizer Γ a v
local notation "Transport" => OriginalOrientedBasedCutTransport R a
local notation "T" => referenceOrderedOrientedStabilizer M a

variable (J : Deck S.val ≃* componentStabilizer R.val a v) (K : ℍ ≃ₜ ℍ) (hK : IsotopicToIdentity K)
  (hJ : ∀ (g : Deck S.val) (z : ℍ), K ((g : PSL2) • z) = ((J g).val : PSL2) • K z)
  (hWords : ∀ i,
      (∃ j, pslConjugateOrInverse (P.generator j) (J (Q.generator i)).val) ∨
      (∃ j, pslConjugateOrInverse (a j).deck (J (Q.generator i)).val))

local notation "u" => originalRelativeChildAut P a hS Q M N v J K hK hJ hWords
local notation "p" => mappingClassOf P M
local notation "q" => mappingClassOf Q N

include i₀ in
/-- The child outer class depends on the ambient outer marking alone. -/
theorem originalRelativeChildOuter_change_ambient_base
    (f g : M.geometricAut) (h : p f = p g) (F : Transport f.val) (G : Transport g.val)
    (b d : Deck Γ) (hb : F.chambers v = b • v) (hd : G.chambers v = d • v) :
    q (u f F b hb) = q (u g G d hd) := by
  let : M.inner.Normal := M.inner_normal
  have hn : f/g ∈ M.inner := QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨c,hc⟩ := (M.inner_mem _).mp hn
  let A : M.geometricAut := ⟨MulAut.conj c,M.all_inner c⟩
  have hA : f/g = A := Subtype.ext hc
  have hf : f = A*g := div_eq_iff_eq_mul.mp hA
  cases hf
  let B := OriginalOrientedBasedCutTransport.inner (a := a) c
  have hc₀ : B.chambers v = c • v := rfl
  have hcd : (B.mul G).chambers v = (A.val d*c) • v := by
    change B.chambers (G.chambers v) = _
    rw [hd,B.equivariant,hc₀,mul_smul]
  rw [originalRelativeChildOuter_change_transport P a hS i₀ Q M N v J K hK hJ hWords
    (A*g) F (B.mul G) b (A.val d*c) hb hcd]
  rw [originalRelativeChildAut_mul P a hS Q M N v J K hK hJ hWords A g B G c d hc₀ hd,map_mul]
  have hi : u A B c hc₀ = 1 :=
    originalRelativeChildAut_inner P a hS Q M N v J K hK hJ hWords c
  rw [hi,map_one,one_mul]

include i₀ in
/-- The homomorphism on the actual oriented ordered cut stabilizer
restricts every based representative to the same original child class. -/
theorem exists_original_oriented_child_restriction (hArea : area Γ univ ≠ ⊤) :
    ∃ φ : T →* MappingClass Q N, ∀ (k : T) (f : M.geometricAut) (_ : p f = k.val.val)
      (F : Transport f.val) (d : Deck Γ) (hd : F.chambers v = d • v),
      φ k = q (u f F d hd) := by
  classical
  choose f hf hw using exists_original_oriented_cut_based_representative P M a
  let F (k : T) : Transport (f k).val :=
    Classical.choice (OriginalOrientedBasedCutTransport.exists_of_geometric (a := a)
      P hS i₀ hArea (f k).val ((M.geometric_mem _).mp (f k).property) (hw k))
  let d (k : T) : Deck Γ := ((F k).exists_return_deck hS i₀ v).choose
  have hd (k : T) : (F k).chambers v = d k • v :=
    ((F k).exists_return_deck hS i₀ v).choose_spec
  let φ (k : T) := q (u (f k) (F k) (d k) (hd k))
  have hAny (k : T) (g : M.geometricAut) (hg : p g = k.val.val)
      (G : Transport g.val) (e : Deck Γ) (he : G.chambers v = e • v) :
      φ k = q (u g G e he) :=
    originalRelativeChildOuter_change_ambient_base P a hS i₀ Q M N v J K hK hJ hWords
      (f k) g ((hf k).trans hg.symm) (F k) G (d k) e (hd k) he
  have hMul (k l : T) : φ (k*l) = φ k * φ l := by
    have hfMul : p (f k*f l) = (k*l).val.val := by rw [map_mul,hf,hf]; rfl
    have hdMul : ((F k).mul (F l)).chambers v = ((f k).val (d l)*d k) • v := by
      change (F k).chambers ((F l).chambers v) = _
      rw [hd,(F k).equivariant,hd,mul_smul]
    rw [hAny (k*l) (f k*f l) hfMul ((F k).mul (F l)) ((f k).val (d l)*d k) hdMul,
      originalRelativeChildAut_mul P a hS Q M N v J K hK hJ hWords
        (f k) (f l) (F k) (F l) (d k) (d l) (hd k) (hd l),map_mul]
  have hOne : φ 1 = 1 := by
    have h := hMul 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one (φ 1)).symm)
  exact ⟨{ toFun := φ, map_one' := hOne, map_mul' := hMul },hAny⟩

end WP.V5.Local.CutTree
