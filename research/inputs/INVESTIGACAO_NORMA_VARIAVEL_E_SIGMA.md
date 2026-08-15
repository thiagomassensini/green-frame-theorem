# Investigação: variar a norma junto com $\sigma$

## Resultado central

Há três operações matematicamente diferentes que costumam ser chamadas de
“variar a norma”:

1. **trocar apenas a régua usada para medir o mesmo resultante**;
2. **trocar a lei que converte amplitude em massa/energia**;
3. **deixar a nova norma redefinir o próprio readout do operador**.

Elas não têm a mesma consequência.

- No caso 1, os zeros brutos não mudam.
- No caso 2, o equilíbrio deixa de ser apenas $2\sigma=1$ e passa a ser uma
  superfície de compatibilidade.
- No caso 3, o operador muda; para potência diferente de 2 ele deixa de ser
  linear e deixa de viver numa geometria de Hilbert.

## 1. Operador canônico usado no teste

Foi preservada a geometria de câmeras, sementes e brackets do script original,
mas a amplitude foi aberta para

$$
\psi_{\sigma,t}(n)
= n^{-\sigma}
\bigl(\cos(-t\log n),\,\sin(-t\log n)\bigr).
$$

O operador linear bruto permaneceu

$$
R(\sigma,t)=\sum_e z_e(\sigma,t),
$$

onde os $z_e$ são as sementes e os brackets. Nenhum peso foi inserido depois
do bracket.

## 2. Variar somente a norma de medição não move zero

Para qualquer matriz simétrica positiva definida $A$,

$$
\|R\|_A^2=R^\mathsf{T} A R=0
\quad\Longleftrightarrow\quad
R=0.
$$

Logo, até uma família $A=A(\sigma,t)$ pode deformar a curvatura, a escala e o
condicionamento do score, mas não cria nem remove zeros brutos enquanto
$A(\sigma,t)$ continuar positiva definida.

O mesmo vale para trocar a potência do score. Para $q\ge 1$, uma normalização
compatível com Hölder é

$$
S_q=
\frac{\|\sum_e z_e\|_2^q}
{N^{q-1}\sum_e\|z_e\|_2^q}.
$$

O numerador continua zerando exatamente quando $R=0$. Entretanto, o valor do
score varia violentamente com $q$, portanto thresholds de scores com potências
diferentes não são comparáveis.

Exemplo na C2, $M=4096$, usando a família artificialmente balanceada
$\sigma=1/q$, perto da primeira altura:

| $q$ | $\sigma=1/q$ | melhor $t$ local | $\|R\|_2^2$ | score $S_q$ |
|---:|---:|---:|---:|---:|
| 1.5 | 0.666667 | 14.114383 | 1.6613e-2 | 2.0890e-4 |
| 1.8 | 0.555556 | 14.131958 | 1.9508e-3 | 1.0547e-6 |
| 2.0 | 0.500000 | 14.134727 | 5.24e-13 | 2.39e-17 |
| 2.2 | 0.454545 | 14.132479 | 1.3630e-3 | 5.0071e-9 |
| 2.5 | 0.400000 | 14.122449 | 6.6979e-3 | 8.2053e-10 |
| 3.0 | 0.333333 | 14.093366 | 1.8627e-2 | 9.6832e-12 |
| 4.0 | 0.250000 | 13.738351 | 3.7481e-2 | 3.6589e-16 |

O caso $q=4$ é o alerta mais claro: o score fica da ordem de $10^{-16}$,
mas o resultante bruto tem norma ao quadrado da ordem de $10^{-2}$. Portanto,
variar a potência do score pode fabricar **aparência numérica de zero**, mas não
um zero do operador.

## 3. Identidade local exata entre $\sigma$ e $t$

Se $J(x,y)=(-y,x)$ é a rotação de 90 graus, então para cada estado

$$
\partial_t\psi_{\sigma,t}(n)
=J\,\partial_\sigma\psi_{\sigma,t}(n).
$$

Como sementes, brackets e soma são operações reais lineares que comutam com
$J$, segue exatamente que

$$
\partial_tR=J\,\partial_\sigma R.
$$

Em um zero $(\sigma_0,t_0)$, escrevendo
$a=\partial_\sigma R(\sigma_0,t_0)$, temos

$$
D R(\sigma_0,t_0)=[a,Ja],
\qquad
\det D R=\|a\|_2^2.
$$

Se $a\neq0$, o zero é simples e isolado no plano $(\sigma,t)$. Além disso,

$$
R(\sigma_0+\delta,t_0+\tau)
=a\,\delta+Ja\,\tau+O(\delta^2+\tau^2),
$$

e, na norma euclidiana,

$$
\|R\|_2^2
=\|a\|_2^2(\delta^2+\tau^2)+O(3).
$$

Consequência: variar $t$ não consegue compensar um deslocamento transversal de
$\sigma$. O melhor ajuste local é $\tau=0$, e o residual cresce
quadraticamente em $\delta$.

### Verificação numérica

Na C2, $M=16384$, perto da primeira altura:

$$
(\sigma_0,t_0)
\approx(0.5000000775,14.1347253918),
$$

$$
\partial_\sigma R
\approx(0.67106934,0.44476785),
$$

$$
\partial_t R
\approx(-0.44476786,0.67106935)
=J\partial_\sigma R,
$$

$$
\|\partial_\sigma R\|_2^2
\approx0.64815250.
$$

Logo,

$$
\min_t\|R(\sigma,t)\|_2^2
\approx0.64815\,(\sigma-1/2)^2
$$

na vizinhança desse zero. O mesmo padrão foi verificado nas câmeras
2, 3, 4, 5, 7 e 9.

## 4. Se a lei amplitude → massa também variar

Considere uma camada de carry de profundidade $k$ numa base $b$. A amplitude
é modelada por

$$
a_k=b^{-k\sigma}.
$$

Introduza uma energia de potência $q$ com peso de profundidade
$w_k=b^{\eta k}$:

$$
E_{q,\eta}(k)
=w_k|a_k|^q
=b^{-k(q\sigma-\eta)}.
$$

A massa do carry escala como $b^{-k}$. Portanto, a compatibilidade geral é

$$
q\sigma-\eta=1.
$$

Definindo o defeito de compatibilidade

$$
\Theta(q,\eta,\sigma)=q\sigma-\eta-1,
$$

temos:

- $\Theta=0$: equilíbrio;
- $\Theta>0$: profundidades grandes ficam subpesadas;
- $\Theta<0$: profundidades grandes ficam sobrepesadas.

O caso canônico é

$$
q=2,\qquad \eta=0,
$$

e então

$$
\Theta=2\sigma-1,
\qquad
\Theta=0\Longleftrightarrow\sigma=\tfrac12.
$$

Duas deformações importantes:

- trocar a potência e manter pesos neutros: $\sigma_c=1/q$;
- manter a norma quadrática e variar o peso: $\sigma_c=(1+\eta)/2$.

Se for escolhido $q(\sigma)=1/\sigma$, ou
$\eta(\sigma)=2\sigma-1$, toda posição de $\sigma$ pode ser declarada
“equilibrada”. Isso não refuta a rigidez: significa que a régua foi alterada em
cada ponto para cancelar exatamente o tilt que deveria medir.

## 5. Quando a norma redefine o readout

Em uma geometria de potência $q$, o gradiente natural da energia não é mais a
soma linear. Um candidato é

$$
R_q=\sum_e \|z_e\|_2^{q-2}z_e.
$$

Para $q=2$, recupera-se $R_2=\sum_e z_e$. Para $q\neq2$, o readout é
não linear.

Foi feita uma continuação numérica exploratória da raiz em $(\sigma,t)$, na
C2, partindo do ponto canônico. A rama permaneceu estável entre os cutoffs
1024, 4096 e 16384:

| $q$ | $\sigma$ da raiz q-dual, $M=16384$ | $t$ |
|---:|---:|---:|
| 1.8 | 0.44571631 | 14.41421689 |
| 1.9 | 0.45093739 | 14.29209276 |
| 2.0 | 0.50000008 | 14.13472539 |
| 2.1 | 0.61383172 | 14.00546189 |
| 2.2 | 0.70993207 | 13.94484159 |
| 2.5 | 0.85194964 | 13.87350410 |
| 3.0 | 0.92846960 | 13.83061132 |

Essa rama **não** satisfaz $q\sigma=1$. Portanto, o q-dual ingênuo não é a
extensão canônica do mecanismo de carry: ele muda simultaneamente a projeção, o
peso relativo das coordenadas e a lei de ressonância. O resultado é útil como
contraexemplo metodológico: não basta substituir 2 por $q$ e chamar o novo
objeto de mesmo operador.

Esse teste é finito e exploratório; não constitui afirmação sobre o limite
infinito.

## Conclusão

A afirmação mais forte sustentada pela investigação é:

> Sob um operador fixo, qualquer família de normas quadráticas positivas pode
> mudar a escala do residual, mas não o conjunto de zeros. A rigidez transversal
> vem do próprio mapa $(\sigma,t)\mapsto R$, pois
> $\partial_tR=J\partial_\sigma R$.

O equilíbrio $\sigma=1/2$ é a forma canônica da condição mais geral
$q\sigma-\eta=1$, depois que se fixa, uma vez por todas, a geometria
quadrática sem pesos móveis: $q=2$, $\eta=0$.

Permitir que a norma acompanhe $\sigma$ pode cancelar o tilt por construção,
mas nesse momento deixa-se de testar estados diferentes no mesmo operador e
passa-se a trocar de operador/espaço a cada valor de $\sigma$.
