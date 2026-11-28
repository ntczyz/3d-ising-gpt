import Torus89

namespace Three91

def det3 (a b c d e f g h i : ℚ) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

-- Matrix of single paths after removing a first and a last step:
-- counts have common factor multinomial/(n*(n-1)).
theorem port_volume (x y z : ℚ) :
    det3 (x^2-x) (x*y) (x*z) (y*x) (y^2-y) (y*z)
      (z*x) (z*y) (z^2-z) = x*y*z*(x+y+z-1) := by
  unfold det3
  ring

theorem diagonal_step (d c next : ℚ) (hd : d≥1)
    (path : (d+1)^3*next=(3*d+3)*(3*d+2)*(3*d+1)*c) :
    (d+1)^6*(next^3/(27*(3*(d+1)-1)^2)) =
    27*(3*d+2)*(3*d+1)^3*(3*d-1)^2*(c^3/(27*(3*d-1)^2)) := by
  have h1 : 3*d-1≠0 := by linarith
  have h2 : 3*(d+1)-1≠0 := by linarith
  have h3 : (d+1)^3≠0 := by positivity
  have hn : next=((3*d+3)*(3*d+2)*(3*d+1)*c)/(d+1)^3 :=
    (eq_div_iff h3).2 (by linarith only [path])
  rw [hn]
  field_simp [h1,h2,h3]
  ring

-- After averaging over the collision pair's y coordinate, the spectator
-- kernel is an elliptic quartic. Capital A,B are transverse Fourier phases.
theorem contact_quartic (x a b t : ℂ) (hx : x≠0) :
    x^2*((1-t*((1+x)*(1+a/x)+b))^2-4*t^2*b*(1+x)*(1+a/x)) =
    (x-t*((1+x)*(x+a)+b*x))^2-4*t^2*b*x*(1+x)*(x+a) := by
  field_simp [hx]
  ring

theorem contact_edge (t : ℚ) :
    (1-t*((1+1)*(1+1)+1))^2-4*t^2*1*(1+1)*(1+1) =
    (1-9*t)*(1-t) := by ring

-- Enforcing zero values on the collision set recovers the killed
-- transfer equation. This argument also works coefficientwise.
theorem projected_resolvent {V : Type*} [AddCommGroup V] (q : V →+ V)
    (walk : V → V) (g f contact : V) (hg : q g=g) (hf : q f=f)
    (hc : q contact=0) (unrestricted : g-walk g=f-contact) :
    g-q (walk (q g))=f := by
  have h := congrArg q unrestricted
  simpa only [map_sub,hg,hf,hc,sub_zero] using h

-- For symmetric Fourier amplitudes the contact row of U(phi) is
-- phi + 2 times its mean. Its explicit inverse removes triple counting.
theorem spectator_inverse {I : Type*} (avg : (I → ℚ) →ₗ[ℚ] ℚ)
    (norm : avg (fun _ => 1)=1) (row : I → ℚ) :
    let phi := row - ((2/3:ℚ)*avg row) • (fun _ => (1:ℚ))
    ∀ k, phi k+2*avg phi=row k := by
  intro phi k
  dsimp only [phi]
  rw [map_sub,map_smul,norm]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one]
  ring

theorem contact_fiber (x : ℚ) :
    (16*x-((1+x)^2+x))^2-4*x*(1+x)^2 =
       (x^2-23*x+1)*(x^2-7*x+1) := by ring

def returnCount (n : ℕ) : ℕ := ((List.range (n+1)).map (fun a =>
  ((List.range (n-a+1)).map (fun b =>
    (Torus89.bc n a * Torus89.bc (n-a) b)^2)).sum)).sum

def arithmeticReturn (p : ℕ) : ℕ := ((List.range p).map (fun n =>
  returnCount n * 16^(p-1-n))).sum

def contactTrace (p : ℕ) : ℤ :=
  let row := fun x : ℕ => ((List.range p).filter (fun y =>
    (y:ℤ)^2 % p = (((x:ℤ)^2-23*x+1)*((x:ℤ)^2-7*x+1)) % p)).length
  (p:ℤ)-1-(((List.range p).map row).sum : ℕ)

def good := [11,13,17,19,23,29,31]
theorem contact_counts :
    good.map contactTrace = [0,2,-6,8,0,6,-4] ∧
    good.all (fun p => (contactTrace p-(arithmeticReturn p:ℤ))%(p:ℤ)==0)=true := by
  native_decide

end Three91
