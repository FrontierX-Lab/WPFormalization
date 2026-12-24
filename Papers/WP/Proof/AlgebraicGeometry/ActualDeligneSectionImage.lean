import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePullbackRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePullbackSections

/-! Comparing the adjoints of identified pullbacks in the actual open coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite
open scoped DirectSum

namespace Coefficients

variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
    {ι : Type} (O : ι → X.Opens) (F : Frames M O)
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N) (hO : iSup O = ⊤)

variable {κ : Type} (T : κ → Y.Opens) (G : Frames N T) (hT : iSup T = ⊤)
    {i : ι} {j : κ} {U : X.Opens} {V : Y.Opens}

def imageOf (k : V ≤ f ⁻¹ᵁ U) (s : Γ(M,U)) : Γ(N,V) :=
  N.val.map (homOfLE k).op
    ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) b.hom).val.app (op U) s)

theorem image_read (hi : U ≤ O i) (k : V ≤ f ⁻¹ᵁ U) (hj : V ≤ T j) (s : Γ(M,U)) :
    actualOpenFrameSections (G j) hj (imageOf f b k s) =
      (multiplier O F f b hO T G hi k hj : Γ(Y,V)) *
        f.appLE U V k (actualOpenFrameSections (F i) hi s) := by
  let A := actualRankOneFrame_pullback O F f b hO i
  have he := transfer (actualOpenFrameSections A (k.trans (f.preimage_mono hi)))
    (actualOpenFrameSections (G j) hj) (imageOf f b k s)
  unfold imageOf A at he
  rw [actualOpenFrameSections_restrict A (f.preimage_mono hi) k,
    actualRankOneFrame_pullback_sections O F f b hO hi s] at he
  exact he

theorem image_natural {M' : X.Modules} {N' : Y.Modules}
    (c : (Scheme.Modules.pullback f).obj M' ≅ N') (a : M ⟶ M') (u : N ⟶ N')
    (e : (Scheme.Modules.pullback f).map a ≫ c.hom = b.hom ≫ u)
    (k : V ≤ f ⁻¹ᵁ U) (s : Γ(M,U)) :
    u.app V (imageOf f b k s) = imageOf f c k (a.app U s) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have he := congrArg (adj.homEquiv _ _) e
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at he
  let t := ((adj.homEquiv _ _) b.hom).val.app (op U) s
  have hh : ((adj.homEquiv _ _) c.hom).val.app (op U) (a.app U s) =
      u.app (f ⁻¹ᵁ U) t :=
    congrArg (fun z : M ⟶ (Scheme.Modules.pushforward f).obj N' => z.app U s) he
  change u.app V (N.val.map (homOfLE k).op t) =
    N'.val.map (homOfLE k).op (((adj.homEquiv _ _) c.hom).val.app (op U) (a.app U s))
  rw [hh]
  exact PresheafOfModules.naturality_apply u.val (homOfLE k).op t

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
