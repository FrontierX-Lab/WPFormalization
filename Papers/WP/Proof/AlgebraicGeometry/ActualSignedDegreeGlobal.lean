import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeIdentification

/-! Degree zero Čech cohomology is the space of global sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

open WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} {V : X.Opens} {U : Fin m → X.Opens}

def global (F : TopCat.Sheaf (ModuleCat.{0} K) X) (h : iSup U = ⊤) :
    Sec F ⊤ ≃ₗ[K] ker (openCoverZeroLinearDifferential F U) := by
  let t := LinearMap.pi fun i => cut F (le_top : U i ≤ ⊤)
  have ht (x : Sec F ⊤) : t x ∈ ker (openCoverZeroLinearDifferential F U) := by
    apply Subtype.ext
    funext i j
    change cut F (inf_le_left : U i ⊓ U j ≤ _) (cut F le_top x) -
      cut F inf_le_right (cut F le_top x) = 0
    rw [cut_cut, cut_cut, sub_self]
  apply LinearEquiv.ofBijective (t.codRestrict _ ht)
  constructor
  · intro x y hxy
    apply F.eq_of_locally_eq' U ⊤ (fun _ => homOfLE le_top) h.ge
    exact fun i => congrFun (congrArg Subtype.val hxy) i
  · intro z
    have hc : TopCat.Presheaf.IsCompatible F.obj U z.val := by
      intro i j
      exact sub_eq_zero.mp (congrFun (congrFun (congrArg Subtype.val
        (show openCoverZeroLinearDifferential F U z.val = 0 from z.property)) i) j)
    obtain ⟨a, ha, _⟩ := TopCat.Sheaf.existsUnique_gluing' F U ⊤
      (fun _ => homOfLE le_top) h.ge z.val hc
    exact ⟨a, Subtype.ext (funext ha)⟩

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
