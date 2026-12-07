# Resource use of the completeness work on CompCert 3.18

This file records the tokens and the agent hours used by the work of this branch. The branch ports the completeness work on CompCert 3.17 to CompCert 3.18 and reuses its specification, its proofs and its changes of the compiler, so the figures are the sum of two parts: the work on release 3.17, and the port. The work on release 3.17 counts the workflow of agents that wrote the specification and the coordinating session with its agents that did the rest. The port counts its coordinating session and its agents.

Tokens are summed from the usage that each request to a model reports. The run time of an agent is the time from its first to its last recorded step. The agent hours of a group of agents are the sum of their run times.

The first table gives the two parts and their sum. Each row is one part. The columns are the number of agents, the sum of their run times in hours, the number of requests to a model, and the tokens of these requests in billions.

| part | agents | agent hours | requests | tokens (billions) |
|---|---|---|---|---|
| work on release 3.17 | 394 | 185.0 | 19,312 | 5.438 |
| port to release 3.18 | 29 | 6.3 | 1,275 | 0.400 |
| total | 423 | 191.3 | 20,587 | 5.838 |

The second table gives the tokens of the total by model. Each row is one model. The columns are the number of requests and the four token counts that a request reports: input outside the cache, input written to the cache, input read from the cache, and output. Claude Fable 5.2 ran the two coordinating sessions, the proof agents and the code agents. Claude Fable 5.1 ran the reading, planning and review agents.

| model | requests | input | cache write | cache read | output |
|---|---|---|---|---|---|
| Claude Fable 5.2 | 16,657 | 34,084 | 298,319,667 | 4,741,327,357 | 30,135,420 |
| Claude Fable 5.1 | 3,930 | 114,120 | 97,265,528 | 652,892,108 | 17,883,184 |
| total | 20,587 | 148,204 | 395,585,195 | 5,394,219,465 | 48,018,604 |

The four counts of the total row add up to 5.84 billion tokens.

The third table gives the agent hours of the total by kind of agent. Each row is one kind of agent, with the number of agents of that kind and the sum of their run times in hours.

| kind of agent | agents | agent hours |
|---|---|---|
| proof agents | 145 | 68.3 |
| code agents | 55 | 30.8 |
| reading, planning and review agents | 223 | 92.2 |
| total | 423 | 191.3 |
